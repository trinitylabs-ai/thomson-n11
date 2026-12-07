//! Pure-Rust arbitrary-precision rational, IEEE-754 exact conversion,
//! exact square-root floor/ceil, and rigorous trigonometric enclosures.

use num_bigint::{BigInt, Sign};
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use sha2::{Digest, Sha256};
use std::fs::File;
use std::io::Read;
use std::path::Path;

pub type Rat = BigRational;

/// Parse an exact rational from either `"p/q"`, an integer `"n"`, or a decimal `"0.566898"`.
pub fn parse_rat(s: &str) -> Result<Rat, String> {
    let s = s.trim();
    if let Some((a, b)) = s.split_once('/') {
        let num = BigInt::parse_bytes(a.trim().as_bytes(), 10)
            .ok_or_else(|| format!("bad rational numerator: {s}"))?;
        let den = BigInt::parse_bytes(b.trim().as_bytes(), 10)
            .ok_or_else(|| format!("bad rational denominator: {s}"))?;
        if den.is_zero() {
            return Err(format!("zero denominator: {s}"));
        }
        return Ok(Rat::new(num, den));
    }
    if let Some((int_part, frac_part)) = s.split_once('.') {
        let neg = int_part.starts_with('-');
        let int_clean = int_part.trim_start_matches('-').trim_start_matches('+');
        let digits = format!("{int_clean}{frac_part}");
        let mut num = BigInt::parse_bytes(digits.as_bytes(), 10)
            .ok_or_else(|| format!("bad decimal: {s}"))?;
        if neg {
            num = -num;
        }
        let den = BigInt::from(10u32).pow(frac_part.len() as u32);
        return Ok(Rat::new(num, den));
    }
    let num = BigInt::parse_bytes(s.as_bytes(), 10)
        .ok_or_else(|| format!("bad integer: {s}"))?;
    Ok(Rat::from_integer(num))
}

/// Exact rational value of an IEEE-754 binary64 `f64` (zero rounding error).
/// Matches Python's `Fraction(float(x))`.
pub fn rat_from_f64(x: f64) -> Result<Rat, String> {
    if !x.is_finite() {
        return Err(format!("non-finite f64: {x}"));
    }
    if x == 0.0 {
        return Ok(Rat::zero());
    }
    let bits = x.to_bits();
    let sign = if (bits >> 63) != 0 { -1i8 } else { 1i8 };
    let exp_bits = ((bits >> 52) & 0x7ff) as i32;
    let frac_bits = bits & ((1u64 << 52) - 1);
    let (mantissa, exp): (u64, i32) = if exp_bits == 0 {
        // Subnormal
        (frac_bits, 1 - 1023 - 52)
    } else {
        // Normal
        ((1u64 << 52) | frac_bits, exp_bits - 1023 - 52)
    };
    let mut num = BigInt::from(mantissa);
    if sign < 0 {
        num = -num;
    }
    if exp >= 0 {
        Ok(Rat::from_integer(num << (exp as usize)))
    } else {
        Ok(Rat::new(num, BigInt::one() << ((-exp) as usize)))
    }
}

/// Exact integer ratio `(p, q)` of a finite `f64` with `q = 2^k` (or `1`), reduced.
pub fn f64_as_integer_ratio(x: f64) -> Result<(BigInt, BigInt), String> {
    let r = rat_from_f64(x)?;
    Ok((r.numer().clone(), r.denom().clone()))
}

pub fn rat_i64(n: i64, d: i64) -> Rat {
    Rat::new(BigInt::from(n), BigInt::from(d))
}

/// Exact floor of `r` as `BigInt`.
pub fn rat_floor(r: &Rat) -> BigInt {
    r.floor().to_integer()
}

/// Exact ceil of `r` as `BigInt`.
pub fn rat_ceil(r: &Rat) -> BigInt {
    r.ceil().to_integer()
}

/// Exact floor of `r * scale` as `i64`.
pub fn floor_scaled_i64(r: &Rat, scale: i64) -> i64 {
    let scaled = r * Rat::from_integer(BigInt::from(scale));
    rat_floor(&scaled).to_i64().expect("floor_scaled_i64 overflow")
}

/// Exact ceil of `r * scale` as `i64`.
pub fn ceil_scaled_i64(r: &Rat, scale: i64) -> i64 {
    let scaled = r * Rat::from_integer(BigInt::from(scale));
    rat_ceil(&scaled).to_i64().expect("ceil_scaled_i64 overflow")
}

/// Exact integer square-root floor `q` such that `q^2 <= n < (q+1)^2`.
pub fn isqrt_bigint(n: &BigInt) -> BigInt {
    assert!(!n.is_negative(), "isqrt of negative number");
    let q = n.sqrt();
    assert!(&q * &q <= *n);
    let q1 = &q + BigInt::one();
    assert!(*n < &q1 * &q1);
    q
}

/// Exact floor of `sqrt(x) * s` for `x >= 0`, verified with exact inequalities:
/// `q^2 * den <= num * s^2 < (q + 1)^2 * den`.
pub fn sqrt_floor_scaled(x: &Rat, s: i64) -> i64 {
    assert!(!x.is_negative(), "sqrt_floor_scaled of negative rational");
    let s_big = BigInt::from(s);
    let lhs_num = x.numer() * &s_big * &s_big;
    let den = x.denom();
    let quot = &lhs_num / den;
    let q = isqrt_bigint(&quot);
    assert!(&q * &q * den <= lhs_num);
    let q1 = &q + BigInt::one();
    assert!(lhs_num < &q1 * &q1 * den);
    q.to_i64().expect("sqrt_floor_scaled overflow")
}

/// Exact rational enclosure `[lo, hi]` for `atan(x)` using alternating Taylor series
/// (`0 < x < 1`, `terms` even -> lower bound, `terms + 1` -> upper bound).
pub fn atan_bounds(x: &Rat, pairs: usize) -> (Rat, Rat) {
    let mut sum = Rat::zero();
    let x2 = x * x;
    let mut xp = x.clone();
    for k in 0..(2 * pairs) {
        let term = &xp / Rat::from_integer(BigInt::from(2 * k + 1));
        if k % 2 == 0 {
            sum += term;
        } else {
            sum -= term;
        }
        xp *= &x2;
    }
    let lo = sum.clone();
    let next_term = &xp / Rat::from_integer(BigInt::from(4 * pairs + 1));
    let hi = sum + next_term;
    assert!(lo < hi);
    (lo, hi)
}

/// Rigorous Machin enclosure `[pi_lo, pi_hi]` for π (`16*atan(1/5) - 4*atan(1/239)`),
/// accurate to > 100 bits.
pub fn pi_bounds() -> (Rat, Rat) {
    let (a_lo, a_hi) = atan_bounds(&rat_i64(1, 5), 24);
    let (b_lo, b_hi) = atan_bounds(&rat_i64(1, 239), 12);
    let c16 = Rat::from_integer(BigInt::from(16));
    let c4 = Rat::from_integer(BigInt::from(4));
    let lo = &c16 * &a_lo - &c4 * &b_hi;
    let hi = &c16 * &a_hi - &c4 * &b_lo;
    assert!(lo < hi);
    (lo, hi)
}

/// Rigorous Taylor enclosure `[cos_lo, cos_hi]` for `cos(x)` on `0 <= x <= 4`.
/// Uses 25 alternating terms (`x^50 / 50!` remainder).
pub fn cos_rat_bounds(x: &Rat) -> (Rat, Rat) {
    assert!(!x.is_negative());
    let x2 = x * x;
    let mut v = Rat::one();
    let mut a = Rat::one();
    for j in 1..25u64 {
        let denom = BigInt::from((2 * j - 1) * (2 * j));
        a = -a * &x2 / Rat::from_integer(denom);
        v += &a;
    }
    // Remainder <= x^50 / 50!
    let mut fact50 = BigInt::one();
    for j in 2..=50u64 {
        fact50 *= j;
    }
    let mut x50 = Rat::one();
    for _ in 0..25 {
        x50 *= &x2;
    }
    let rem = x50 / Rat::from_integer(fact50);
    (v.clone() - &rem, v + rem)
}

/// Rigorous enclosure `[cos_lo, cos_hi]` for `cos(deg * π / 180)` for `0 <= deg <= 180`.
/// Since `cos` is decreasing on `[0, π]`, `cos(hi) <= cos(deg) <= cos(lo)`.
pub fn cos_deg_bounds(deg: &Rat, pi: &(Rat, Rat)) -> (Rat, Rat) {
    let c180 = Rat::from_integer(BigInt::from(180));
    let rad_lo = deg * &pi.0 / &c180;
    let rad_hi = deg * &pi.1 / &c180;
    let (c_at_hi_lo, _) = cos_rat_bounds(&rad_hi);
    let (_, c_at_lo_hi) = cos_rat_bounds(&rad_lo);
    assert!(c_at_hi_lo <= c_at_lo_hi);
    (c_at_hi_lo, c_at_lo_hi)
}

/// Compute lowercase hex SHA-256 of a file.
pub fn sha256_file(path: &Path) -> Result<String, String> {
    let mut f = File::open(path).map_err(|e| format!("open {}: {e}", path.display()))?;
    let mut hasher = Sha256::new();
    let mut buf = [0u8; 65536];
    loop {
        let n = f.read(&mut buf).map_err(|e| format!("read {}: {e}", path.display()))?;
        if n == 0 {
            break;
        }
        hasher.update(&buf[..n]);
    }
    let digest = hasher.finalize();
    Ok(digest.iter().map(|b| format!("{b:02x}")).collect())
}

/// Compute lowercase hex SHA-256 of raw bytes.
#[allow(dead_code)]
pub fn sha256_bytes(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    digest.iter().map(|b| format!("{b:02x}")).collect()
}

/// Approximate `Rat` as `f64` for display logging only (never used in proof checks).
pub fn rat_to_f64_approx(r: &Rat) -> f64 {
    let scale = BigInt::from(10u64).pow(18);
    let scaled = rat_floor(&(r * Rat::from_integer(scale.clone())));
    scaled.to_f64().unwrap_or(f64::NAN) / 1e18
}

/// BigInt from signed parts helper.
pub fn bigint_is_zero(n: &BigInt) -> bool {
    n.sign() == Sign::NoSign
}
