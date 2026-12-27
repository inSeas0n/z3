/*++
Copyright (c) 2006 Microsoft Corporation

Module Name:

    smt2scanner.cpp

Abstract:

    <abstract>

Author:

    Leonardo de Moura (leonardo) 2011-03-09.

Revision History:

--*/
#include "parsers/smt2/smt2scanner.h"
#include "parsers/util/parser_params.hpp"
#include "util/buffer.h"
#include <climits>

namespace smt2 {

    static constexpr uint32_t k_smt2_pow10_u32[10] = {
        1u, 10u, 100u, 1000u, 10000u,
        100000u, 1000000u, 10000000u, 100000000u, 1000000000u
    };

    static constexpr uint64_t k_smt2_pow10_u64[19] = {
        1ull,
        10ull,
        100ull,
        1000ull,
        10000ull,
        100000ull,
        1000000ull,
        10000000ull,
        100000000ull,
        1000000000ull,
        10000000000ull,
        100000000000ull,
        1000000000000ull,
        10000000000000ull,
        100000000000000ull,
        1000000000000000ull,
        10000000000000000ull,
        100000000000000000ull,
        1000000000000000000ull
    };

    static constexpr signed char k_hex_val[256] = {
        -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
        -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
        -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
         0, 1, 2, 3, 4, 5, 6, 7, 8, 9,-1,-1,-1,-1,-1,-1,
        -1,10,11,12,13,14,15,-1,-1,-1,-1,-1,-1,-1,-1,-1,
        -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
        -1,10,11,12,13,14,15,-1,-1,-1,-1,-1,-1,-1,-1,-1,
        -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
        -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
        -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
        -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
        -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
        -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
        -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
        -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
        -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1
    };

    static void limbs_mul_add_pow10(buffer<unsigned, false, 64> & limbs, uint32_t mult, uint32_t addend) {
        uint64_t factor = mult;
        uint64_t carry = addend;
        unsigned * data = limbs.data();
        unsigned sz = limbs.size();
        for (unsigned j = 0; j < sz; ++j) {
            uint64_t prod = static_cast<uint64_t>(data[j]) * factor + carry;
            data[j] = static_cast<unsigned>(prod);
            carry = prod >> 32;
        }
        if (carry != 0)
            limbs.push_back(static_cast<unsigned>(carry));
    }

    static rational pow10_rational(unsigned n) {
        if (n <= 18)
            return rational(static_cast<int64_t>(k_smt2_pow10_u64[n]));
        constexpr unsigned k_chunk = 18;
        rational base(static_cast<int64_t>(k_smt2_pow10_u64[k_chunk]));
        unsigned q = n / k_chunk;
        unsigned r = n % k_chunk;
        rational res;
        if (q <= (1u << 20)) {
            res = power(base, q);
        }
        else {
            res = rational::one();
            rational p = base;
            while (q > 0) {
                if (q & 1u)
                    res *= p;
                q >>= 1;
                if (q > 0)
                    p *= p;
            }
        }
        if (r > 0)
            res *= rational(static_cast<int64_t>(k_smt2_pow10_u64[r]));
        return res;
    }

    static void set_bv_from_u64_words(rational & dst, uint64_t const * words, unsigned num_words,
                                      uint64_t tail, unsigned tail_bits) {
        SASSERT(tail_bits < 64);
        buffer<unsigned, false, 64> limbs;
        if (tail_bits == 0) {
            for (unsigned i = num_words; i > 0; --i) {
                uint64_t cur = words[i - 1];
                limbs.push_back(static_cast<unsigned>(cur));
                limbs.push_back(static_cast<unsigned>(cur >> 32));
            }
        }
        else {
            unsigned rshift = 64u - tail_bits;
            uint64_t lo = tail;
            for (unsigned i = num_words; i > 0; --i) {
                uint64_t cur = words[i - 1];
                uint64_t out = lo | (cur << tail_bits);
                limbs.push_back(static_cast<unsigned>(out));
                limbs.push_back(static_cast<unsigned>(out >> 32));
                lo = cur >> rshift;
            }
            if (lo != 0) {
                limbs.push_back(static_cast<unsigned>(lo));
                if ((lo >> 32) != 0)
                    limbs.push_back(static_cast<unsigned>(lo >> 32));
            }
        }
        dst = rational(limbs.data(), limbs.size());
    }

    void scanner::next() {
        if (m_cache_input)
            m_cache.push_back(m_curr);
        if (m_at_eof)
            throw scanner_exception("unexpected end of file");
        if (m_interactive) {
            m_curr = m_stream->get();
            if (m_stream->eof())
                m_at_eof = true;
        }
        else if (m_bpos < m_bend) {
            m_curr = m_buffer[m_bpos];
            m_bpos++;
        }
        else {
            m_stream->read(m_buffer, SCANNER_BUFFER_SIZE);
            m_bend = static_cast<unsigned>(m_stream->gcount());
            m_bpos = 0;
            if (m_bpos == m_bend) {
                m_at_eof = true;
            }
            else {
                m_curr = m_buffer[m_bpos];
                m_bpos++;
            }
        }
        m_spos++;
    }

    void scanner::read_comment() {
        SASSERT(curr() == ';');
        next();
        while (true) {
            char c = curr();
            if (m_at_eof)
                return;
            if (c == '\n') {
                next();
                new_line();
                return;
            }
            next();
        }
    }
    
    void scanner::read_multiline_comment() {
        SASSERT(curr() == '|');
        next();
        while (true) {
            char c = curr();
            if (m_at_eof)
                return;
            if (c == '\n') {
                next();
                new_line();
                continue;
            }
            next();
            if (c == '|' && curr() == '#') {
                next();
                return;
            }
        }
    }

    scanner::token scanner::read_quoted_symbol() {
        SASSERT(curr() == '|');
        m_string.reset();
        next();
        while (true) {
            char c = curr();
            if (m_at_eof) {
                throw scanner_exception("unexpected end of quoted symbol", m_line, m_spos);
            }
            else if (c == '|') {
                next();
                m_string.push_back(0);
                m_id = m_string.begin();
                m_quoted = true;
                TRACE(scanner, tout << "new quoted symbol: " << m_id << "\n";);
                return SYMBOL_TOKEN;
            }
            else if (c == '\\') {
                // SMT-LIB 2.5+ gives '\' no special meaning inside a quoted symbol
                throw scanner_exception("invalid character '\\' in quoted symbol", m_line, m_spos);
            }
            else if (c == '\n')
                new_line();
            m_string.push_back(c);
            next();
        }
    }

    scanner::token scanner::read_symbol_core() {
        while (!m_at_eof) {
            char c = curr();
            signed char n = m_normalized[static_cast<unsigned char>(c)];
            if (n == 'a' || n == '0' || n == '-') {
                m_string.push_back(c);
                next();
            }
            else {
                m_string.push_back(0);
                m_id = m_string.begin();
                TRACE(scanner, tout << "new symbol: " << m_id << "\n";);
                return SYMBOL_TOKEN;
            }
        }
        if (!m_string.empty()) {
            m_string.push_back(0);
            m_id = m_string.begin();
            return SYMBOL_TOKEN;
        }
        return EOF_TOKEN;
    }

    scanner::token scanner::read_symbol() {
        SASSERT(m_normalized[static_cast<unsigned>(curr())] == 'a' || curr() == ':' || curr() == '-');
        m_string.reset();
        m_string.push_back(curr());
        next();
        return read_symbol_core();
    }

    scanner::token scanner::read_number() {
        SASSERT('0' <= curr() && curr() <= '9');
        uint64_t acc = static_cast<uint64_t>(curr() - '0');
        unsigned ndigits = (acc != 0) ? 1u : 0u;
        next();

        // Fast path for integers with <= 18 significant digits.
        while (!m_at_eof) {
            char c = curr();
            unsigned d = static_cast<unsigned>(static_cast<unsigned char>(c) - static_cast<unsigned char>('0'));
            if (d <= 9) {
                if (ndigits == 0) {
                    if (d != 0) {
                        acc = d;
                        ndigits = 1;
                    }
                }
                else if (ndigits < 18) {
                    acc = acc * 10ull + d;
                    ++ndigits;
                }
                else {
                    break;
                }
                next();
            }
            else if (c == '.') {
                break;
            }
            else {
                m_number = static_cast<int64_t>(acc);
                TRACE(scanner, tout << "new number: " << m_number << "\n";);
                return INT_TOKEN;
            }
        }
        if (m_at_eof) {
            m_number = static_cast<int64_t>(acc);
            TRACE(scanner, tout << "new number: " << m_number << "\n";);
            return INT_TOKEN;
        }

        // General path: > 18 significant digits and/or decimal fraction.
        bool is_float = false;
        bool big = false;
        buffer<unsigned, false, 64> limbs;
        uint32_t chunk = 0;
        unsigned chunk_len = 0;
        unsigned frac_digits = 0;
        unsigned pending_zeros = 0;

        auto promote = [&]() {
            SASSERT(!big && ndigits == 18);
            big = true;
            limbs.push_back(static_cast<unsigned>(acc));
            limbs.push_back(static_cast<unsigned>(acc >> 32));
        };

        auto push_digit = [&](unsigned d) {
            if (!big) {
                if (ndigits == 0) {
                    if (d == 0)
                        return;
                    acc = d;
                    ndigits = 1;
                    return;
                }
                if (ndigits < 18) {
                    acc = acc * 10ull + d;
                    ++ndigits;
                    return;
                }
                promote();
                chunk = d;
                chunk_len = 1;
                return;
            }
            chunk = chunk * 10u + d;
            ++chunk_len;
            if (chunk_len == 9) {
                limbs_mul_add_pow10(limbs, k_smt2_pow10_u32[9], chunk);
                chunk = 0;
                chunk_len = 0;
            }
        };

        auto flush_zeros = [&](unsigned z) {
            if (!big && ndigits == 0)
                return;
            while (!big && z > 0) {
                unsigned room = 18 - ndigits;
                if (room == 0) {
                    promote();
                    break;
                }
                unsigned take = z < room ? z : room;
                acc *= k_smt2_pow10_u64[take];
                ndigits += take;
                z -= take;
            }
            while (z > 0) {
                unsigned room = 9 - chunk_len;
                unsigned take = z < room ? z : room;
                chunk *= k_smt2_pow10_u32[take];
                chunk_len += take;
                z -= take;
                if (chunk_len == 9) {
                    limbs_mul_add_pow10(limbs, k_smt2_pow10_u32[9], chunk);
                    chunk = 0;
                    chunk_len = 0;
                }
            }
        };

        while (!m_at_eof) {
            char c = curr();
            unsigned d = static_cast<unsigned>(static_cast<unsigned char>(c) - static_cast<unsigned char>('0'));
            if (d <= 9) {
                if (is_float) {
                    if (d == 0) {
                        ++pending_zeros;
                    }
                    else {
                        if (pending_zeros > 0) {
                            flush_zeros(pending_zeros);
                            frac_digits += pending_zeros;
                            pending_zeros = 0;
                        }
                        push_digit(d);
                        ++frac_digits;
                    }
                }
                else {
                    push_digit(d);
                }
                next();
            }
            else if (c == '.') {
                if (is_float)
                    break;
                is_float = true;
                next();
            }
            else {
                break;
            }
        }

        if (!big) {
            m_number = static_cast<int64_t>(acc);
        }
        else {
            if (chunk_len > 0)
                limbs_mul_add_pow10(limbs, k_smt2_pow10_u32[chunk_len], chunk);
            m_number = rational(limbs.data(), limbs.size());
        }
        if (frac_digits > 0)
            m_number /= pow10_rational(frac_digits);
        TRACE(scanner, tout << "new number: " << m_number << "\n";);
        return is_float ? FLOAT_TOKEN : INT_TOKEN;
    }

    scanner::token scanner::read_signed_number() {
        SASSERT(curr() == '-');
        next();
        if ('0' <= curr() && curr() <= '9') {
            scanner::token r = read_number();
            m_number.neg();
            return r;
        }
        else {
            // it is a symbol.
            m_string.reset();
            m_string.push_back('-');
            return read_symbol_core();
        }
    }

    scanner::token scanner::read_string() {
        SASSERT(curr() == '\"');
        next();
        m_string.reset();
        while (true) {
            char c = curr();
            if (m_at_eof)
                throw scanner_exception("unexpected end of string", m_line, m_spos);
            if (c == '\n') {
                new_line();
            }
            else if (c == '\"') {
                next();
                if (curr() != '\"') {
                    m_string.push_back(0);
                    return STRING_TOKEN;
                }
            }
            m_string.push_back(c);
            next();
        }
    }

    scanner::token scanner::read_bv_literal() {
        SASSERT(curr() == '#');
        next();
        char c = curr();
        if (c == 'f') {
            std::string value("#f");
            next();
            while ((curr() >= '0' && curr() <= '9') || curr() == 'm' || curr() == '-') {
                value.push_back(curr()); next();
            }
            m_id = symbol(value.c_str());
            return SYMBOL_TOKEN;
        }
        if (c == 'x') {
            next();
            m_bv_size = 0;
            uint64_t acc = 0;
            unsigned nibbles = 0;
            while (!m_at_eof) {
                int v = k_hex_val[static_cast<unsigned char>(curr())];
                if (v < 0)
                    break;
                if (nibbles == 16) {
                    buffer<uint64_t, false, 32> words;
                    words.push_back(acc);
                    uint64_t tail = static_cast<uint64_t>(v);
                    unsigned tail_nibbles = 1;
                    ++nibbles;
                    next();
                    while (!m_at_eof) {
                        int v2 = k_hex_val[static_cast<unsigned char>(curr())];
                        if (v2 < 0)
                            break;
                        if (tail_nibbles == 16) {
                            words.push_back(tail);
                            tail = 0;
                            tail_nibbles = 0;
                        }
                        tail = (tail << 4) | static_cast<uint64_t>(v2);
                        ++tail_nibbles;
                        ++nibbles;
                        next();
                    }
                    if (tail_nibbles == 16) {
                        words.push_back(tail);
                        tail = 0;
                        tail_nibbles = 0;
                    }
                    m_bv_size = nibbles * 4;
                    set_bv_from_u64_words(m_number, words.data(), words.size(), tail, tail_nibbles * 4);
                    return BV_TOKEN;
                }
                acc = (acc << 4) | static_cast<uint64_t>(v);
                ++nibbles;
                next();
            }
            if (nibbles == 0) {
                m_number = rational(0);
                throw scanner_exception("invalid empty bit-vector literal", m_line, m_spos);
            }
            m_bv_size = nibbles * 4;
            if (acc <= static_cast<uint64_t>(INT64_MAX))
                m_number = static_cast<int64_t>(acc);
            else
                m_number = rational(acc, rational::ui64());
            return BV_TOKEN;
        }
        else if (c == 'b') {
            next();
            m_bv_size = 0;
            uint64_t acc = 0;
            unsigned bits = 0;
            while (!m_at_eof) {
                c = curr();
                if (c != '0' && c != '1')
                    break;
                if (bits == 64) {
                    buffer<uint64_t, false, 32> words;
                    words.push_back(acc);
                    uint64_t tail = static_cast<uint64_t>(c - '0');
                    unsigned tail_bits = 1;
                    ++bits;
                    next();
                    while (!m_at_eof) {
                        c = curr();
                        if (c != '0' && c != '1')
                            break;
                        if (tail_bits == 64) {
                            words.push_back(tail);
                            tail = 0;
                            tail_bits = 0;
                        }
                        tail = (tail << 1) | static_cast<uint64_t>(c - '0');
                        ++tail_bits;
                        ++bits;
                        next();
                    }
                    if (tail_bits == 64) {
                        words.push_back(tail);
                        tail = 0;
                        tail_bits = 0;
                    }
                    m_bv_size = bits;
                    set_bv_from_u64_words(m_number, words.data(), words.size(), tail, tail_bits);
                    return BV_TOKEN;
                }
                acc = (acc << 1) | static_cast<uint64_t>(c - '0');
                ++bits;
                next();
            }
            if (bits == 0) {
                m_number = rational(0);
                throw scanner_exception("invalid empty bit-vector literal", m_line, m_spos);
            }
            m_bv_size = bits;
            if (acc <= static_cast<uint64_t>(INT64_MAX))
                m_number = static_cast<int64_t>(acc);
            else
                m_number = rational(acc, rational::ui64());
            return BV_TOKEN;
        }
        else if (c == '|') {
            read_multiline_comment();
            return NULL_TOKEN;
        }
        else {
            throw scanner_exception("invalid bit-vector literal, expecting 'x' or 'b'", m_line, m_spos);
        }
    }

    scanner::scanner(cmd_context & ctx, std::istream& stream, bool interactive) :
        ctx(ctx),
        m_interactive(interactive),
        m_spos(0),
        m_curr(0), // avoid Valgrind warning
        m_at_eof(false),
        m_line(1),
        m_pos(0),
        m_bv_size(UINT_MAX),
        m_bpos(0),
        m_bend(0),
        m_stream(&stream),
        m_cache_input(false) {


        for (int i = 0; i < 256; ++i) {
            m_normalized[i] = (signed char) i;
        }
        m_normalized[static_cast<int>('\t')] = ' ';
        m_normalized[static_cast<int>('\r')] = ' ';
        // assert ('a' < 'z');
        for (char ch = 'b'; ch <= 'z'; ++ch) {
            m_normalized[static_cast<int>(ch)] = 'a';
        }
        for (char ch = 'A'; ch <= 'Z'; ++ch) {
            m_normalized[static_cast<int>(ch)] = 'a';
        }
        // assert ('0' < '9', '9' - '0' == 9);
        for (char ch = '1'; ch <= '9'; ++ch) {
            m_normalized[static_cast<int>(ch)] = '0';
        }
        // SMT2 "Symbols": ~ ! @ $ % ^ & * _ - + = < > . ? /
        m_normalized[static_cast<int>('~')] = 'a';
        m_normalized[static_cast<int>('!')] = 'a';
        m_normalized[static_cast<int>('@')] = 'a';
        m_normalized[static_cast<int>('$')] = 'a';
        m_normalized[static_cast<int>('%')] = 'a';
        m_normalized[static_cast<int>('^')] = 'a';
        m_normalized[static_cast<int>('&')] = 'a';
        m_normalized[static_cast<int>('*')] = 'a';
        m_normalized[static_cast<int>('_')] = 'a';
        m_normalized[static_cast<int>('-')] = '-';
        m_normalized[static_cast<int>('+')] = 'a';
        m_normalized[static_cast<int>('=')] = 'a';
        m_normalized[static_cast<int>('<')] = 'a';
        m_normalized[static_cast<int>('>')] = 'a';
        m_normalized[static_cast<int>('.')] = 'a';
        m_normalized[static_cast<int>('?')] = 'a';
        m_normalized[static_cast<int>('/')] = 'a';
        m_normalized[static_cast<int>(',')] = 'a';
        next();
    }

    scanner::token scanner::scan() {
        m_quoted = false;
        while (true) {
            signed char c = curr();
            token t;
            
            m_pos = m_spos;

            if (m_at_eof)
                return EOF_TOKEN;

            switch (m_normalized[(unsigned char) c]) {
            case ' ':
                next();
                break;
            case '\n':
                next();
                new_line();
                break;
            case ';':
                read_comment();
                break;
            case ':':
                read_symbol();
                return KEYWORD_TOKEN;
            case '(':
                next();
                return LEFT_PAREN;
            case ')':
                next();
                return RIGHT_PAREN;
            case '|':
                return read_quoted_symbol();
            case 'a':
                return read_symbol();
            case '"':
                return read_string();
            case '0':
                return read_number();
            case '#':
                t = read_bv_literal();
                if (t == NULL_TOKEN) break;
                return t;
            case '-':
                if (ctx.params().m_smtlib2_compliant)
                    return read_symbol();
                else
                    return read_signed_number();
            default: {
                scanner_exception ex("unexpected character", m_line, m_spos);
                next();
                throw ex;
            }}
        }
    }

    char const * scanner::cached_str(unsigned begin, unsigned end) {
        m_cache_result.reset();
        // A signed char may be negative; isspace accepts only unsigned-char values or EOF.
        while (begin < end && isspace(static_cast<unsigned char>(m_cache[begin])))
            begin++;
        // The trailing byte also needs conversion to avoid a negative isspace argument.
        while (begin < end && isspace(static_cast<unsigned char>(m_cache[end-1])))
            end--;
        for (unsigned i = begin; i < end; ++i)
            m_cache_result.push_back(m_cache[i]);
        m_cache_result.push_back(0);
        return m_cache_result.begin();
    }

    void scanner::reset_input(std::istream & stream, bool interactive) {
        m_stream = &stream;
        m_interactive = interactive;
        m_at_eof = false;
        m_bpos = 0;
        m_bend = 0;
        next();
    }
}

