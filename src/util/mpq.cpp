/*++
Copyright (c) 2006 Microsoft Corporation

Module Name:

    mpq.cpp

Abstract:

    <abstract>

Author:

    Leonardo de Moura (leonardo) 2010-06-21.

Revision History:

--*/
#include "util/mpq.h"
#include "util/buffer.h"
#include "util/warning.h"
#include "util/z3_exception.h"
#include <climits>
#include <cstdlib>
#include <numeric>

template<bool SYNCH>
mpq_manager<SYNCH>::~mpq_manager() {
    del(m_tmp1);
    del(m_tmp2);
    del(m_tmp3);
    del(m_tmp4);
    del(m_q_tmp1);
    del(m_q_tmp2);
}


template<bool SYNCH>
bool mpq_manager<SYNCH>::small_addmul(mpq const& a, mpq const& b, mpq const& c, mpq& d) {
    int64_t an = a.m_num.value(), ad = a.m_den.value();
    int64_t bn = b.m_num.value(), bd = b.m_den.value();
    int64_t cn = c.m_num.value(), cd = c.m_den.value();
    // Three 20-bit factors and their sum fit in signed 64 bits.
    if ((std::abs(an) | ad | std::abs(bn) | bd | std::abs(cn) | cd) >= (1 << 20))
        return false;
    int64_t n = an * bd * cd + bn * cn * ad;
    int64_t den = ad * bd * cd;
    int64_t g = std::gcd(n, den);
    set(d.m_num, n / g);
    set(d.m_den, den / g);
    return true;
}

template<bool SYNCH>
bool mpq_manager<SYNCH>::rat_lt(mpq const & a, mpq const & b) {
    if (is_small(a) && is_small(b))
        return int64_t(a.m_num.value()) * b.m_den.value() < int64_t(b.m_num.value()) * a.m_den.value();
    mpz const & na = a.numerator();
    mpz const & nb = b.numerator();
    int sign_a = this->sign(na);
    int sign_b = this->sign(nb);
    if (sign_a < 0) {
        if (sign_b >= 0) return true;
    }
    else if (sign_a == 0) {
        if (sign_b > 0)       return true;
        SASSERT(sign_b <= 0); return false;
    }
    else {
        SASSERT(sign_a > 0);
        if (sign_b <= 0) return false;
    }
    SASSERT((sign_a > 0 && sign_b > 0) ||
            (sign_a < 0 && sign_b < 0));
    mpz const & da = a.denominator();
    mpz const & db = b.denominator();

    if (SYNCH) {
        mpq tmp1;
        mpq tmp2;
        mul(na, db, tmp1);
        mul(nb, da, tmp2);
        bool r = lt(tmp1, tmp2);
        del(tmp1);
        del(tmp2);
        return r;
    }
    else {
        mul(na, db, m_q_tmp1);
        mul(nb, da, m_q_tmp2);
        return lt(m_q_tmp1, m_q_tmp2);
    }
}

template<bool SYNCH>
void mpq_manager<SYNCH>::floor(mpq const & a, mpz & f) {
    if (is_int(a)) {
        set(f, a.m_num);
        return;
    }
    bool is_neg_num = is_neg(a.m_num);
    machine_div(a.m_num, a.m_den, f);
    if (is_neg_num)
        sub(f, this->mk_z(1), f);
}

template<bool SYNCH>
void mpq_manager<SYNCH>::ceil(mpq const & a, mpz & c) {
    if (is_int(a)) {
        set(c, a.m_num);
        return;
    }
    bool is_pos_num = is_pos(a.m_num);
    machine_div(a.m_num, a.m_den, c);
    if (is_pos_num)
        add(c, this->mk_z(1), c);
}

template<bool SYNCH>
void mpq_manager<SYNCH>::gcd(unsigned sz, mpq const * as, mpq & g) {
    switch (sz) {
    case 0:
        reset(g);
        return;
    case 1:
        set(g, as[0]);
        abs(g);
        return;
    default:
        break;
    }
    gcd(as[0], as[1], g);
    for (unsigned i = 2; i < sz; ++i) {
        if (is_one(g))
            return;
        gcd(g, as[i], g);
    }
}

template<bool SYNCH>
std::string mpq_manager<SYNCH>::to_string(mpq const & a) const {
    if (is_int(a))
        return to_string(a.m_num);
    return to_string(a.m_num) + "/" + to_string(a.m_den);
}

template<bool SYNCH>
void mpq_manager<SYNCH>::display(std::ostream & out, mpq const & a) const {
    if (is_int(a)) {
        display(out, a.m_num);
    }
    else {
        display(out, a.m_num);
        out << "/";
        display(out, a.m_den);
    }
}

template<bool SYNCH>
void mpq_manager<SYNCH>::display_smt2(std::ostream & out, mpq const & a, bool decimal) const {
    if (is_int(a)) {
        display_smt2(out, a.m_num, decimal);
    }
    else {
        out << "(/ ";
        display_smt2(out, a.m_num, decimal);
        out << " ";
        display_smt2(out, a.m_den, decimal);
        out << ")";
    }
}

template<bool SYNCH>
void mpq_manager<SYNCH>::display_decimal(std::ostream & out, mpq const & a, unsigned prec, bool truncate) {
    mpz n1, d1, v1;
    get_numerator(a, n1);
    get_denominator(a, d1);
    if (is_neg(a)) {
        out << "-";
        neg(n1);
    }
    mpz ten(10);
    div(n1, d1, v1);
    display(out, v1);
    rem(n1, d1, n1);
    if (is_zero(n1))
        goto end; // number is an integer
    out << ".";
    for (unsigned i = 0; i < prec; ++i) {
        mul(n1, ten, n1);
        div(n1, d1, v1);
        SASSERT(lt(v1, ten));
        display(out, v1);
        rem(n1, d1, n1);
        if (is_zero(n1))
            goto end; // number is precise
    }
    if (!truncate) out << "?";
 end:
    del(ten); del(n1); del(d1); del(v1);
}

static constexpr uint32_t k_mpq_pow10_u32[10] = {
    1u, 10u, 100u, 1000u, 10000u,
    100000u, 1000000u, 10000000u, 100000000u, 1000000000u
};

static constexpr uint64_t k_mpq_pow10_u64[19] = {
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

template<bool SYNCH>
class decimal_mpz_builder {
    mpz_manager<SYNCH> & m;
    uint64_t m_acc = 0;
    unsigned m_ndigits = 0;
    bool m_big = false;
    uint32_t m_chunk = 0;
    unsigned m_chunk_len = 0;
#ifndef _MP_GMP
    buffer<digit_t, false, 64> m_limbs;
#endif
    mpz m_val;
    mpz m_tmp;

    void flush_chunk(uint32_t mult, uint32_t addend) {
#ifndef _MP_GMP
        if constexpr (sizeof(digit_t) == 4) {
            uint64_t factor = mult;
            uint64_t carry = addend;
            digit_t * data = m_limbs.data();
            unsigned sz = m_limbs.size();
            for (unsigned j = 0; j < sz; ++j) {
                uint64_t prod = static_cast<uint64_t>(data[j]) * factor + carry;
                data[j] = static_cast<digit_t>(prod);
                carry = prod >> 32;
            }
            if (carry != 0)
                m_limbs.push_back(static_cast<digit_t>(carry));
            return;
        }
        else
#endif
        {
            mpz factor(static_cast<int>(mult));
            mpz add_z(static_cast<int>(addend));
            m.mul(m_val, factor, m_tmp);
            m.add(m_tmp, add_z, m_val);
        }
    }

    void promote_to_big() {
        SASSERT(!m_big && m_ndigits == 18);
        m_big = true;
#ifndef _MP_GMP
        if constexpr (sizeof(digit_t) == 4) {
            m_limbs.push_back(static_cast<digit_t>(m_acc));
            m_limbs.push_back(static_cast<digit_t>(m_acc >> 32));
            return;
        }
        else
#endif
        {
            m.set(m_val, static_cast<int64_t>(m_acc));
        }
    }

public:
    explicit decimal_mpz_builder(mpz_manager<SYNCH> & mgr) : m(mgr) {}
    ~decimal_mpz_builder() {
        m.del(m_val);
        m.del(m_tmp);
    }

    void push_digit(unsigned d) {
        SASSERT(d <= 9);
        if (!m_big) {
            if (m_ndigits == 0) {
                if (d == 0)
                    return;
                m_acc = d;
                m_ndigits = 1;
                return;
            }
            if (m_ndigits < 18) {
                m_acc = m_acc * 10ull + d;
                ++m_ndigits;
                return;
            }
            promote_to_big();
            m_chunk = d;
            m_chunk_len = 1;
            return;
        }
        m_chunk = m_chunk * 10u + d;
        ++m_chunk_len;
        if (m_chunk_len == 9) {
            flush_chunk(k_mpq_pow10_u32[9], m_chunk);
            m_chunk = 0;
            m_chunk_len = 0;
        }
    }

    void push_zeros(unsigned z) {
        if (!m_big && m_ndigits == 0)
            return;
        while (!m_big && z > 0) {
            unsigned room = 18 - m_ndigits;
            if (room == 0) {
                promote_to_big();
                break;
            }
            unsigned take = z < room ? z : room;
            m_acc *= k_mpq_pow10_u64[take];
            m_ndigits += take;
            z -= take;
        }
        while (z > 0) {
            unsigned room = 9 - m_chunk_len;
            unsigned take = z < room ? z : room;
            m_chunk *= k_mpq_pow10_u32[take];
            m_chunk_len += take;
            z -= take;
            if (m_chunk_len == 9) {
                flush_chunk(k_mpq_pow10_u32[9], m_chunk);
                m_chunk = 0;
                m_chunk_len = 0;
            }
        }
    }

    bool is_big() const { return m_big; }
    uint64_t small_value() const { SASSERT(!m_big); return m_acc; }

    void finish(mpz & dst, bool neg_sign) {
        if (!m_big) {
            if (m_ndigits == 0) {
                m.set(dst, 0);
            }
            else {
                m.set(dst, neg_sign ? -static_cast<int64_t>(m_acc) : static_cast<int64_t>(m_acc));
            }
            return;
        }
        if (m_chunk_len > 0) {
            flush_chunk(k_mpq_pow10_u32[m_chunk_len], m_chunk);
            m_chunk = 0;
            m_chunk_len = 0;
        }
#ifndef _MP_GMP
        if constexpr (sizeof(digit_t) == 4) {
            m.set_digits(dst, m_limbs.size(), m_limbs.data());
        }
        else
#endif
        {
            m.swap(dst, m_val);
        }
        if (neg_sign)
            m.neg(dst);
    }
};

template<bool SYNCH>
void mpq_manager<SYNCH>::set(mpq & a, char const * val) {
    char const * str = val;
    bool sign = false;
    while (*str == ' ') ++str;
    if (*str == '-') {
        sign = true;
        ++str;
    }

    decimal_mpz_builder<SYNCH> num_builder(*this);
    while (*str && *str != '/' && *str != '.' && *str != 'e' && *str != 'E') {
        unsigned d = static_cast<unsigned>(static_cast<unsigned char>(*str) - static_cast<unsigned char>('0'));
        if (d <= 9)
            num_builder.push_digit(d);
        ++str;
    }

    if (!*str) {
        num_builder.finish(a.m_num, sign);
        reset_denominator(a);
        return;
    }

    if (*str == '/') {
        num_builder.finish(a.m_num, false);
        ++str;
        decimal_mpz_builder<SYNCH> den_builder(*this);
        while (*str && *str != 'e' && *str != 'E') {
            unsigned d = static_cast<unsigned>(static_cast<unsigned char>(*str) - static_cast<unsigned char>('0'));
            if (d <= 9)
                den_builder.push_digit(d);
            ++str;
        }
        if (*str == 'e' || *str == 'E')
            throw default_exception("mixing rational/scientific notation");
        den_builder.finish(a.m_den, false);
        if (is_zero(a.m_den))
            throw default_exception("division by zero");
        if (sign)
            neg(a.m_num);
        normalize(a);
        return;
    }

    // Decimal ('.') and/or scientific ('e'/'E') notation.
    unsigned frac_digits = 0;
    unsigned last_digit = 0;
    if (*str == '.') {
        ++str;
        unsigned pending_zeros = 0;
        while (*str && *str != 'e' && *str != 'E') {
            unsigned d = static_cast<unsigned>(static_cast<unsigned char>(*str) - static_cast<unsigned char>('0'));
            if (d == 0) {
                ++pending_zeros;
            }
            else if (d <= 9) {
                if (pending_zeros > 0) {
                    num_builder.push_zeros(pending_zeros);
                    frac_digits += pending_zeros;
                    pending_zeros = 0;
                }
                num_builder.push_digit(d);
                last_digit = d;
                ++frac_digits;
            }
            ++str;
        }
    }

    if (frac_digits == 0) {
        num_builder.finish(a.m_num, false);
        reset_denominator(a);
    }
    else if (!num_builder.is_big() && frac_digits <= 18) {
        // Fast exact 64-bit reduction: both numerator and 10^frac_digits fit in [1, 10^18].
        uint64_t num64 = num_builder.small_value();
        uint64_t den64 = k_mpq_pow10_u64[frac_digits];
        if ((last_digit & 1u) == 0 || last_digit == 5u) {
            uint64_t g = std::gcd(num64, den64);
            num64 /= g;
            den64 /= g;
        }
        set(a.m_num, static_cast<int64_t>(num64));
        set(a.m_den, static_cast<int64_t>(den64));
    }
    else {
        // Exact 2^t / 5^t reduction against 10^frac_digits = 2^frac_digits * 5^frac_digits.
        // Because trailing fractional zeros were stripped, last_digit in {1..9}, so 10 does not divide a.m_num.
        num_builder.finish(a.m_num, false);
        if ((last_digit & 1u) != 0 && last_digit != 5u) {
            // Coprime to both 2 and 5 => gcd(a.m_num, 10^frac_digits) == 1.
            if (frac_digits <= 18) {
                set(a.m_den, static_cast<int64_t>(k_mpq_pow10_u64[frac_digits]));
            }
            else {
                mpz ten(10);
                mpz_manager<SYNCH>::power(ten, frac_digits, a.m_den);
            }
        }
        else if ((last_digit & 1u) == 0) {
            // Even and not divisible by 5 => gcd(a.m_num, 10^frac_digits) == 2^p2.
            unsigned tz = this->power_of_two_multiple(a.m_num);
            unsigned p2 = tz < frac_digits ? tz : frac_digits;
            SASSERT(p2 >= 1);
            mpz_manager<SYNCH>::machine_div2k(a.m_num, p2);
            if (frac_digits <= 18) {
                set(a.m_den, static_cast<int64_t>(k_mpq_pow10_u64[frac_digits] >> p2));
            }
            else {
                mpz five(5);
                mpz_manager<SYNCH>::power(five, frac_digits, a.m_den);
                if (frac_digits > p2)
                    mpz_manager<SYNCH>::mul2k(a.m_den, frac_digits - p2);
            }
        }
        else {
            // Ends in 5 (odd) => gcd(a.m_num, 10^frac_digits) == 5^p5.
            SASSERT(last_digit == 5u);
            unsigned p5 = 0;
            mpz five(5), q, r;
            while (p5 < frac_digits) {
                this->machine_div_rem(a.m_num, five, q, r);
                if (!is_zero(r))
                    break;
                this->swap(a.m_num, q);
                ++p5;
            }
            del(q);
            del(r);
            SASSERT(p5 >= 1);
            if (frac_digits == p5) {
                mpz two(2);
                mpz_manager<SYNCH>::power(two, frac_digits, a.m_den);
            }
            else {
                mpz_manager<SYNCH>::power(five, frac_digits - p5, a.m_den);
                mpz_manager<SYNCH>::mul2k(a.m_den, frac_digits);
            }
        }
    }
    TRACE(mpq_set, tout << "[before] a: " << to_string(a) << "\n";);

    if (*str == 'e' || *str == 'E') {
        unsigned long long exp = 0;
        bool exp_sign = false;
        ++str;
        if (*str == '-') {
            exp_sign = true;
            ++str;
        }
        else if (*str == '+') {
            exp_sign = false;
            ++str;
        }
        while (*str) {
            if ('0' <= *str && *str <= '9') {
                SASSERT(*str - '0' <= 9);
                exp = (10 * exp) + static_cast<unsigned long long>(*str - '0');
            }
            else if ('/' == *str) {
                throw default_exception("mixing rational/scientific notation");
            }
            TRACE(mpq_set, tout << "[exp]: " << exp << ", str[0]: " << (*str - '0') << std::endl;);
            ++str;
        }
        if (exp > static_cast<unsigned long long>(UINT_MAX))
            throw default_exception("exponent is too big");
        if (exp > 0) {
            _scoped_numeral<mpq_manager<SYNCH>> _exp(*this);
            _scoped_numeral<mpq_manager<SYNCH>> _qten(*this);
            _qten = 10;
            power(_qten, static_cast<unsigned>(exp), _exp);
            TRACE(mpq_set, tout << "a: " << to_string(a) << ", exp_sign:" << exp_sign << ", exp: " << exp << " " << to_string(_exp) << std::endl;);
            if (exp_sign)
                div(a, _exp, a);
            else
                mul(a, _exp, a);
        }
    }

    if (sign)
        neg(a.m_num);
}

template<bool SYNCH>
void mpq_manager<SYNCH>::power(mpq const & a, unsigned p, mpq & b) {
    if (p == 1) {
        set(b, a);
        return;
    }
    if (p == 0) {
        set(b, 1);
        return;
    }
    if (eq(a, 1)) {
        set(b, 1);
        return;
    }
    if (eq(a, -1)) {
        if (p % 2 == 0)
            set(b, 1);
        else
            set(b, -1);
        return;
    }
    if (eq(a, 0)) {
        set(b, 0);
        return;
    }

    if (p > (1 << 20)) 
        throw default_exception("power is too large to compute");    

    unsigned mask = 1;
    mpq power;
    set(power, a);
    set(b, 1);
    while (mask <= p) {
        if (mask & p)
            mul(b, power, b);
        mul(power, power, power);
        mask = mask << 1;
    }
    del(power);
}

template<bool SYNCH>
double mpq_manager<SYNCH>::get_double(mpq const & a) const {
    double   n;
    double   d;
    n = get_double(a.m_num);
    d = get_double(a.m_den);
    SASSERT(d > 0.0);
    return n/d;
}

template<bool SYNCH>
bool mpq_manager<SYNCH>::root(mpq const & a, unsigned n, mpq & r) {
    return root(a.m_num, n, r.m_num) && root(a.m_den, n, r.m_den);
}

template<bool SYNCH>
unsigned mpq_manager<SYNCH>::prev_power_of_two(mpq const & a) { 
    _scoped_numeral<mpz_manager<SYNCH> > _tmp(*this);
    floor(a, _tmp);
    return prev_power_of_two(_tmp);
}

template<bool SYNCH>
unsigned mpq_manager<SYNCH>::next_power_of_two(mpq const & a) {
    _scoped_numeral<mpz_manager<SYNCH> > _tmp(*this);
    ceil(a, _tmp);
    return next_power_of_two(_tmp);
}

template<bool SYNCH>
template<bool SUB>
void mpq_manager<SYNCH>::lin_arith_op(mpq const& a, mpq const& b, mpq& c, mpz& g, mpz& tmp1, mpz& tmp2, mpz& tmp3) {
    if (is_small(a) && is_small(b)) {
        int64_t an = a.m_num.value(), ad = a.m_den.value();
        int64_t bn = b.m_num.value(), bd = b.m_den.value();
        int64_t gcd = std::gcd(ad, bd);
        // Signed 32-bit numerators and positive 31-bit denominators leave room for both products.
        int64_t n = an * (bd / gcd);
        if (SUB)
            n -= bn * (ad / gcd);
        else
            n += bn * (ad / gcd);
        int64_t d = (ad / gcd) * bd;
        int64_t h = std::gcd(n, gcd);
        set(c.m_num, n / h);
        set(c.m_den, d / h);
        return;
    }
    gcd(a.m_den, b.m_den, g);                   
    if (is_one(g)) {                            
       mul(a.m_num, b.m_den, tmp1);             
       mul(b.m_num, a.m_den, tmp2); 
       if (SUB) sub(tmp1, tmp2, c.m_num); else add(tmp1, tmp2, c.m_num);
       mul(a.m_den, b.m_den, c.m_den);          
    }                                           
    else {                                      
        div(a.m_den, g, tmp3);                  
        // Keep the new denominator separate until b has been read: c may alias b.
        mul(tmp3, b.m_den, tmp1);
        mul(tmp3, b.m_num, tmp2);               
        div(b.m_den, g, tmp3);                  
        mul(tmp3, a.m_num, c.m_num);
        if (SUB) sub(c.m_num, tmp2, tmp3); else add(c.m_num, tmp2, tmp3);
        gcd(tmp3, g, tmp2);
        if (is_one(tmp2)) {
            set(c.m_num, tmp3);
        }                                       
        else {                                  
            div(tmp3, tmp2, c.m_num);
            div(tmp1, tmp2, tmp1);
        }                                       
        set(c.m_den, tmp1);
    }                                           
}

template<bool SYNCH>
void mpq_manager<SYNCH>::rat_mul(mpq const & a, mpq const & b, mpq & c, mpz& g1, mpz& g2, mpz& tmp1, mpz& tmp2) {
    if (is_small(a) && is_small(b)) {
        int64_t an = a.m_num.value(), ad = a.m_den.value();
        int64_t bn = b.m_num.value(), bd = b.m_den.value();
        int64_t gcd1 = std::gcd(an, bd), gcd2 = std::gcd(bn, ad);
        int64_t n = (an / gcd1) * (bn / gcd2);
        int64_t d = (ad / gcd2) * (bd / gcd1);
        set(c.m_num, n);
        set(c.m_den, d);
        return;
    }
#if 1
    gcd(a.m_den, b.m_num, g1);
    gcd(a.m_num, b.m_den, g2);
    div(a.m_num, g2, tmp1);
    div(b.m_num, g1, tmp2);
    mul(tmp1, tmp2, c.m_num);
    div(b.m_den, g2, tmp1);
    div(a.m_den, g1, tmp2);
    mul(tmp1, tmp2, c.m_den);
#else
    mul(a.m_num, b.m_num, c.m_num);
    mul(a.m_den, b.m_den, c.m_den);
    normalize(c);
#endif
}

template<bool SYNCH>
void mpq_manager<SYNCH>::rat_mul(mpz const & a, mpq const & b, mpq & c) {
    STRACE(rat_mpq, tout << "[mpq] " << to_string(a) << " * " << to_string(b) << " == ";); 
    mul(a, b.m_num, c.m_num);
    set(c.m_den, b.m_den);
    normalize(c);
    STRACE(rat_mpq, tout << to_string(c) << "\n";);
}


template<bool SYNCH>
void mpq_manager<SYNCH>::rat_mul(mpq const & a, mpq const & b, mpq & c) {
    STRACE(rat_mpq, tout << "[mpq] " << to_string(a) << " * " << to_string(b) << " == ";); 
    if (SYNCH) {
        mpz g1, g2, tmp1, tmp2;
        rat_mul(a, b, c, g1, g2, tmp1, tmp2);
        del(g1);
        del(g2);
        del(tmp1);
        del(tmp2);
    }
    else {
        rat_mul(a, b, c, m_tmp1, m_tmp2, m_tmp3, m_tmp4);
    }
    STRACE(rat_mpq, tout << to_string(c) << "\n";);
}

template<bool SYNCH>
void mpq_manager<SYNCH>::rat_add(mpq const & a, mpq const & b, mpq & c) {
    STRACE(rat_mpq, tout << "[mpq] " << to_string(a) << " + " << to_string(b) << " == ";); 
    if (SYNCH) {
        mpz_stack tmp1, tmp2, tmp3, g;
        lin_arith_op<false>(a, b, c, g, tmp1, tmp2, tmp3);
        del(tmp1);
        del(tmp2);
        del(tmp3);
        del(g);
    }
    else {
        lin_arith_op<false>(a, b, c, m_tmp1, m_tmp2, m_tmp3, m_tmp4);
    }
    STRACE(rat_mpq, tout << to_string(c) << "\n";);
}

template<bool SYNCH>
void mpq_manager<SYNCH>::rat_sub(mpq const & a, mpq const & b, mpq & c) {
    STRACE(rat_mpq, tout << "[mpq] " << to_string(a) << " - " << to_string(b) << " == ";); 
    if (SYNCH) {
        mpz tmp1, tmp2, tmp3, g;
        lin_arith_op<true>(a, b, c, g, tmp1, tmp2, tmp3);
        del(tmp1);
        del(tmp2);
        del(tmp3);
        del(g);
    }
    else {
        lin_arith_op<true>(a, b, c, m_tmp1, m_tmp2, m_tmp3, m_tmp4);
    }
    STRACE(rat_mpq, tout << to_string(c) << "\n";);
}


#ifndef SINGLE_THREAD
template class mpq_manager<true>;
#endif
template class mpq_manager<false>;
