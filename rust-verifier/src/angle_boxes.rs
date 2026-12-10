//! Bit-exact Pure-Rust implementation of the `Q = 2^72` spherical dot-interval
//! propagation, graph automorphism search, OBBT orbit tightening, binary split gating,
//! and `.npz` certificate box containment checks (`angle_boxes.py` + `face_envelope.py`).

use crate::npy::load_npz_keys;
use crate::rational::{isqrt_bigint, rat_from_f64, Rat};
use num_bigint::BigInt;
use num_traits::{One, Signed, ToPrimitive, Zero};
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;
use std::path::Path;
use std::sync::OnceLock;

pub const PREC: u32 = 72;
pub const Q_I128: i128 = 1i128 << 72;

pub type Pair = (usize, usize);
pub type Box55 = [(i128, i128); 55];

pub const ALL_PAIRS: [Pair; 55] = [
    (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10),
    (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10),
    (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10),
    (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10),
    (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10),
    (5, 6), (5, 7), (5, 8), (5, 9), (5, 10),
    (6, 7), (6, 8), (6, 9), (6, 10),
    (7, 8), (7, 9), (7, 10),
    (8, 9), (8, 10),
    (9, 10),
];

#[inline]
pub fn sort_pair(a: usize, b: usize) -> Pair {
    if a < b { (a, b) } else { (b, a) }
}

#[inline]
pub fn pair_idx(u: usize, v: usize) -> usize {
    let (a, b) = sort_pair(u, v);
    debug_assert!(a < b && b < 11);
    // Row offset for vertex `a`: sum_{k=0..a-1} (10 - k) = a * (21 - a) / 2
    a * (21 - a) / 2 + (b - a - 1)
}

#[inline]
fn q_big() -> BigInt {
    BigInt::one() << PREC
}

#[inline]
fn floor_div(a: &BigInt, d: &BigInt) -> BigInt {
    debug_assert!(d.is_positive());
    let q = a / d;
    let r = a % d;
    if r.is_negative() { q - BigInt::one() } else { q }
}

#[inline]
fn ceil_div(a: &BigInt, d: &BigInt) -> BigInt {
    debug_assert!(d.is_positive());
    let q = a / d;
    let r = a % d;
    if r.is_positive() { q + BigInt::one() } else { q }
}

#[inline]
fn sqrt_up(n: &BigInt) -> BigInt {
    let r = isqrt_bigint(n);
    if &r * &r < *n { r + BigInt::one() } else { r }
}

fn rat_to_iv(x: &Rat) -> (BigInt, BigInt) {
    let qb = q_big();
    let num = x.numer() * &qb;
    let den = x.denom();
    (floor_div(&num, den), ceil_div(&num, den))
}

pub fn endpoints(a: &Rat, b: &Rat) -> Result<(i128, i128), String> {
    if a > b {
        return Err(format!("input interval reversed: {a} > {b}"));
    }
    let lo = rat_to_iv(a).0.to_i128().unwrap_or(-Q_I128).max(-Q_I128);
    let hi = rat_to_iv(b).1.to_i128().unwrap_or(Q_I128).min(Q_I128);
    Ok((lo, hi))
}

fn mul_iv(a: &(BigInt, BigInt), b: &(BigInt, BigInt)) -> (BigInt, BigInt) {
    let qb = q_big();
    let p0 = &a.0 * &b.0;
    let p1 = &a.0 * &b.1;
    let p2 = &a.1 * &b.0;
    let p3 = &a.1 * &b.1;
    let mn = p0.clone().min(p1.clone()).min(p2.clone()).min(p3.clone());
    let mx = p0.max(p1).max(p2).max(p3);
    (floor_div(&mn, &qb), ceil_div(&mx, &qb))
}

fn sq_iv(a: &(BigInt, BigInt)) -> (BigInt, BigInt) {
    let qb = q_big();
    let s0 = &a.0 * &a.0;
    let s1 = &a.1 * &a.1;
    let mn = if (&a.0 * &a.1).is_positive() {
        s0.clone().min(s1.clone())
    } else {
        BigInt::zero()
    };
    let mx = s0.max(s1);
    (floor_div(&mn, &qb), ceil_div(&mx, &qb))
}

fn divide_int_iv(a: &(BigInt, BigInt), n: i64) -> (BigInt, BigInt) {
    let nb = BigInt::from(n);
    (floor_div(&a.0, &nb), ceil_div(&a.1, &nb))
}

fn atan_small(q: i64, n: usize) -> (Rat, Rat) {
    let x = Rat::new(BigInt::one(), BigInt::from(q));
    let x2 = &x * &x;
    let mut pow = x.clone();
    let mut val = Rat::zero();
    for k in 0..n {
        let denom = Rat::from_integer(BigInt::from((2 * k + 1) as i64));
        let term = &pow / denom;
        if k % 2 == 0 {
            val += term;
        } else {
            val -= term;
        }
        pow = &pow * &x2;
    }
    let next_term = &pow / Rat::from_integer(BigInt::from((2 * n + 1) as i64));
    let neighbor = if n % 2 == 0 {
        &val + next_term
    } else {
        &val - next_term
    };
    if val <= neighbor { (val, neighbor) } else { (neighbor, val) }
}

fn pi_iv() -> (BigInt, BigInt) {
    let (a, b) = atan_small(5, 24);
    let (c, d) = atan_small(239, 9);
    let r16 = Rat::from_integer(BigInt::from(16));
    let r4 = Rat::from_integer(BigInt::from(4));
    let lo_rat = &r16 * a - &r4 * d;
    let hi_rat = &r16 * b - &r4 * c;
    (rat_to_iv(&lo_rat).0, rat_to_iv(&hi_rat).1)
}

fn cosine_iv(x: &(BigInt, BigInt)) -> (BigInt, BigInt) {
    let qb = q_big();
    let one = (qb.clone(), qb.clone());
    let x2 = sq_iv(x);
    let mut term = one.clone();
    let mut out = one;
    for k in 1..17i64 {
        term = divide_int_iv(&mul_iv(&term, &x2), (2 * k) * (2 * k - 1));
        if k % 2 == 1 {
            out = (&out.0 - &term.1, &out.1 - &term.0);
        } else {
            out = (&out.0 + &term.0, &out.1 + &term.1);
        }
    }
    let rem = divide_int_iv(&mul_iv(&term, &x2), 33 * 34).1;
    (out.0 - &rem, out.1 + rem)
}

/// Lower bound `cos_sq(51.5 deg)[0]` at precision `Q = 2^72`, cached globally.
pub fn cos_sq_51_5_lo() -> i128 {
    static BOUND: OnceLock<i128> = OnceLock::new();
    *BOUND.get_or_init(|| {
        // deg = 51.5 = 103/2 => deg / 180 = 103 / 360
        let deg_div_180 = Rat::new(BigInt::from(103), BigInt::from(360));
        let ang = mul_iv(&rat_to_iv(&deg_div_180), &pi_iv());
        let c = cosine_iv(&ang);
        let c2 = sq_iv(&c);
        c2.0.to_i128().expect("cos_sq_51_5 fits i128")
    })
}

#[inline]
fn close_clip(ab: (i128, i128)) -> (i128, i128) {
    (ab.0.max(-Q_I128), ab.1.min(Q_I128))
}

fn corrmax(a_iv: (i128, i128), b_iv: (i128, i128)) -> i128 {
    let (a, b) = a_iv;
    let (d, e) = b_iv;
    let (x, y) = if b < d {
        (b, d)
    } else if e < a {
        (a, e)
    } else {
        return Q_I128;
    };
    let qb = q_big();
    let q2 = &qb * &qb;
    let xb = BigInt::from(x);
    let yb = BigInt::from(y);
    let rad = (&q2 - &xb * &xb) * (&q2 - &yb * &yb);
    let num = xb * yb + sqrt_up(&rad);
    ceil_div(&num, &qb).to_i128().unwrap_or(Q_I128).min(Q_I128)
}

fn to_corr(ab: (i128, i128), c: i128) -> (i128, i128) {
    if c == 0 {
        return ab;
    }
    let qb = q_big();
    let qc = BigInt::from(Q_I128 - c);
    let lo = floor_div(&(BigInt::from(ab.0 - c) * &qb), &qc)
        .to_i128()
        .unwrap_or(-Q_I128 - 1)
        .max(-Q_I128 - 1);
    let hi = ceil_div(&(BigInt::from(ab.1 - c) * &qb), &qc)
        .to_i128()
        .unwrap_or(Q_I128 + 1)
        .min(Q_I128 + 1);
    (lo, hi)
}

fn project(a_iv: (i128, i128), b_iv: (i128, i128), c: i128) -> Option<(i128, i128)> {
    let a = close_clip(to_corr(a_iv, c));
    let b = close_clip(to_corr(b_iv, c));
    if a.0 > a.1 || b.0 > b.1 {
        return None;
    }
    let v = -corrmax(a, (-b.1, -b.0));
    let w = corrmax(a, b);
    if c == 0 {
        return Some((v, w));
    }
    let qb = q_big();
    let qc = BigInt::from(Q_I128 - c);
    let lo = c + floor_div(&(&qc * BigInt::from(v)), &qb).to_i128().unwrap();
    let hi = c + ceil_div(&(&qc * BigInt::from(w)), &qb).to_i128().unwrap();
    Some((lo, hi))
}

/// Exact integer-grid spherical dot-interval propagation (`angle_boxes.propagate`).
pub fn propagate(box_in: &Box55, faces: &[[usize; 3]], passes: usize) -> Option<Box55> {
    let bound = cos_sq_51_5_lo();
    let mut x: Box55 = [(-Q_I128, Q_I128); 55];
    for i in 0..55 {
        x[i] = close_clip(box_in[i]);
        if x[i].0 > x[i].1 {
            return None;
        }
    }

    let mut face_triples: BTreeSet<(usize, usize, usize)> = BTreeSet::new();
    for f in faces {
        let mut s = *f;
        s.sort_unstable();
        let e0 = pair_idx(s[0], s[1]);
        let e1 = pair_idx(s[0], s[2]);
        let e2 = pair_idx(s[1], s[2]);
        face_triples.insert((e0, e1, e2));
    }

    let min_face_dot = 2 * bound - Q_I128;
    for &(e0, e1, e2) in &face_triples {
        for k in [e0, e1, e2] {
            x[k].0 = x[k].0.max(min_face_dot);
            if x[k].0 > x[k].1 {
                return None;
            }
        }
    }

    let mut families: Vec<((usize, usize, usize), i128)> = Vec::with_capacity(165 + face_triples.len());
    for a in 0..11 {
        for b in (a + 1)..11 {
            for c in (b + 1)..11 {
                families.push(((pair_idx(a, b), pair_idx(a, c), pair_idx(b, c)), 0));
            }
        }
    }
    for &ft in &face_triples {
        families.push((ft, bound));
    }

    for _ in 0..passes {
        let prev = x;
        for &((a, b, c), s) in &families {
            for (j, k, n) in [(a, b, c), (a, c, b), (b, c, a)] {
                let p = project(x[j], x[k], s)?;
                x[n].0 = x[n].0.max(p.0);
                x[n].1 = x[n].1.min(p.1);
                if x[n].0 > x[n].1 {
                    return None;
                }
            }
        }
        if x == prev {
            break;
        }
    }
    Some(x)
}

pub fn rebox(x: &Box55, p: Pair, lo: &Rat, hi: &Rat) -> Result<Box55, String> {
    let idx = pair_idx(p.0, p.1);
    let (a, b) = endpoints(lo, hi)?;
    let mut out = *x;
    out[idx] = (out[idx].0.max(a), out[idx].1.min(b));
    Ok(out)
}

/// Python-compatible 12-hex-char SHA-256 of `repr(sorted(X.items()))`.
pub fn boxsha(x: &Box55) -> String {
    let mut s = String::with_capacity(3600);
    s.push('[');
    for (i, &(u, v)) in ALL_PAIRS.iter().enumerate() {
        if i > 0 {
            s.push_str(", ");
        }
        let (lo, hi) = x[i];
        s.push_str(&format!("(({u}, {v}), ({lo}, {hi}))"));
    }
    s.push(']');
    let digest = Sha256::digest(s.as_bytes());
    let mut hex = String::with_capacity(12);
    for &b in &digest[..6] {
        hex.push_str(&format!("{b:02x}"));
    }
    hex
}

/// Backtracking automorphism group of an 11-vertex triangulation given its 18 faces.
pub fn automorphisms_from_faces(faces: &[[usize; 3]]) -> Vec<[usize; 11]> {
    let mut face_set: BTreeSet<[usize; 3]> = BTreeSet::new();
    let mut adj = [[false; 11]; 11];
    for f in faces {
        let mut s = *f;
        s.sort_unstable();
        face_set.insert(s);
        adj[s[0]][s[1]] = true; adj[s[1]][s[0]] = true;
        adj[s[0]][s[2]] = true; adj[s[2]][s[0]] = true;
        adj[s[1]][s[2]] = true; adj[s[2]][s[1]] = true;
    }
    let mut deg = [0usize; 11];
    for v in 0..11 {
        deg[v] = (0..11).filter(|&u| adj[v][u]).count();
    }
    let mut out = Vec::new();
    let mut cur = [0usize; 11];
    let mut used = [false; 11];

    fn backtrack(
        k: usize,
        cur: &mut [usize; 11],
        used: &mut [bool; 11],
        adj: &[[bool; 11]; 11],
        deg: &[usize; 11],
        face_set: &BTreeSet<[usize; 3]>,
        out: &mut Vec<[usize; 11]>,
    ) {
        if k == 11 {
            let mut mapped: BTreeSet<[usize; 3]> = BTreeSet::new();
            for f in face_set {
                let mut mf = [cur[f[0]], cur[f[1]], cur[f[2]]];
                mf.sort_unstable();
                mapped.insert(mf);
            }
            if &mapped == face_set {
                out.push(*cur);
            }
            return;
        }
        for w in 0..11 {
            if used[w] || deg[w] != deg[k] {
                continue;
            }
            let ok = (0..k).all(|u| adj[cur[u]][w] == adj[u][k]);
            if ok {
                cur[k] = w;
                used[w] = true;
                backtrack(k + 1, cur, used, adj, deg, face_set, out);
                used[w] = false;
            }
        }
    }

    backtrack(0, &mut cur, &mut used, &adj, &deg, &face_set, &mut out);
    out
}

pub fn box_invariant(x: &Box55, perm: &[usize; 11]) -> bool {
    for (idx, &(u, v)) in ALL_PAIRS.iter().enumerate() {
        let img = pair_idx(perm[u], perm[v]);
        if x[img] != x[idx] {
            return false;
        }
    }
    true
}

pub fn orbit_of_pair(p: Pair, autos: &[[usize; 11]]) -> Vec<Pair> {
    let mut s: BTreeSet<Pair> = BTreeSet::new();
    for a in autos {
        s.insert(sort_pair(a[p.0], a[p.1]));
    }
    s.into_iter().collect()
}

/// Tighten a box using proved exact OBBT bounds (`g724_fresh_any.tighten`).
pub fn tighten(
    x: &Box55,
    faces: &[[usize; 3]],
    autos: &[[usize; 11]],
    applied: &[(Pair, Vec<Pair>, String, Rat)],
    passes: usize,
) -> Result<Option<Box55>, String> {
    let one = Rat::one();
    let neg_one = -Rat::one();
    let inv_flags: Vec<bool> = autos.iter().map(|a| box_invariant(x, a)).collect();
    let mut y = *x;

    for (pair, orbit, sense, price) in applied {
        let mut carry = vec![*pair];
        for &e in orbit {
            if e == *pair {
                continue;
            }
            let can_carry = autos
                .iter()
                .enumerate()
                .any(|(i, a)| inv_flags[i] && sort_pair(a[pair.0], a[pair.1]) == e);
            if can_carry {
                carry.push(e);
            }
        }
        if (sense == "min" && price > &one) || (sense == "max" && -price < neg_one) {
            return Ok(None);
        }
        for e in carry {
            if sense == "min" {
                let lo = if price > &neg_one { price.clone() } else { neg_one.clone() };
                y = rebox(&y, e, &lo, &one)?;
            } else if sense == "max" {
                let neg_p = -price;
                let hi = if neg_p < one { neg_p } else { one.clone() };
                y = rebox(&y, e, &neg_one, &hi)?;
            } else {
                return Err(format!("unknown OBBT sense: {sense}"));
            }
            let idx = pair_idx(e.0, e.1);
            if y[idx].0 > y[idx].1 {
                return Ok(None);
            }
        }
    }
    Ok(propagate(&y, faces, passes))
}

/// Multi-leg threshold gate + single propagation pass (`core_parents/graph_pieces.py::gate`).
pub fn gate_legs(
    x: &Box55,
    legs: &[(Pair, String, Rat)],
    faces: &[[usize; 3]],
    passes: usize,
) -> Result<Option<Box55>, String> {
    let one = Rat::one();
    let neg_one = -Rat::one();
    let mut y = *x;
    for (pair, sense, thresh) in legs {
        let idx = pair_idx(pair.0, pair.1);
        if sense == "min" {
            if thresh > &one {
                return Ok(None);
            }
            let lo_rat = if thresh > &neg_one { thresh.clone() } else { neg_one.clone() };
            let q = endpoints(&lo_rat, &one)?.0;
            y[idx].0 = y[idx].0.max(q);
        } else if sense == "max" {
            if thresh < &neg_one {
                return Ok(None);
            }
            let hi_rat = if thresh < &one { thresh.clone() } else { one.clone() };
            let q = endpoints(&neg_one, &hi_rat)?.1;
            y[idx].1 = y[idx].1.min(q);
        } else {
            return Err(format!("bad leg sense: {sense}"));
        }
    }
    for &(l, h) in &y {
        if l > h {
            return Ok(None);
        }
    }
    Ok(propagate(&y, faces, passes))
}

/// Check whether `outer` (`[(Rat, Rat); 55]`) covers `phys` (`[a/Q, b/Q]`).
pub fn cert_covers_box(outer: &[(Rat, Rat); 55], phys: &Box55) -> bool {
    let qb = q_big();
    for i in 0..55 {
        let a_rat = Rat::new(BigInt::from(phys[i].0), qb.clone());
        let b_rat = Rat::new(BigInt::from(phys[i].1), qb.clone());
        if outer[i].0 > a_rat || outer[i].1 < b_rat {
            return false;
        }
    }
    true
}

/// Binary split gate `L = {pair <= v}`, `R = {pair >= v}` (`g724_fresh_bb.gate`).
pub fn gate(
    x: &Box55,
    faces: &[[usize; 3]],
    pair: Pair,
    side: char,
    v: &Rat,
    passes: usize,
) -> Result<Option<Box55>, String> {
    let one = Rat::one();
    let neg_one = -Rat::one();
    if (side == 'L' && v < &neg_one) || (side == 'R' && v > &one) {
        return Ok(None);
    }
    let y = if side == 'L' {
        let hi = if v < &one { v.clone() } else { one };
        rebox(x, pair, &neg_one, &hi)?
    } else if side == 'R' {
        let lo = if v > &neg_one { v.clone() } else { neg_one };
        rebox(x, pair, &lo, &one)?
    } else {
        return Err(format!("bad split side: {side}"));
    };
    let idx = pair_idx(pair.0, pair.1);
    if y[idx].0 > y[idx].1 {
        Ok(None)
    } else {
        Ok(propagate(&y, faces, passes))
    }
}

pub struct CertBoxMeta {
    pub outer: [(Rat, Rat); 55],
    pub pair: Option<Pair>,
    pub sense: Option<String>,
}

/// Read `int_pairs`, `int_vals`, and optional `pair`, `sense` from a certificate `.npz`.
pub fn read_cert_npz_meta(npz_path: &Path) -> Result<CertBoxMeta, String> {
    let map = load_npz_keys(npz_path, &["int_pairs", "int_vals", "pair", "sense"])?;
    let ip = map
        .get("int_pairs")
        .ok_or_else(|| format!("missing int_pairs in {}", npz_path.display()))?;
    let iv = map
        .get("int_vals")
        .ok_or_else(|| format!("missing int_vals in {}", npz_path.display()))?;
    if ip.shape != vec![55, 2] || iv.shape != vec![55, 2] {
        return Err(format!("bad int_pairs/int_vals shape in {}", npz_path.display()));
    }
    let ip_s = ip.as_i32_slice()?;
    let iv_s = iv.as_f64()?;

    let zero = Rat::zero();
    let mut outer: [(Rat, Rat); 55] = std::array::from_fn(|_| (zero.clone(), zero.clone()));
    let mut seen = [false; 55];
    for r in 0..55 {
        let u = ip_s[2 * r] as usize;
        let v = ip_s[2 * r + 1] as usize;
        let idx = pair_idx(u, v);
        let lo = rat_from_f64(iv_s[2 * r])?;
        let hi = rat_from_f64(iv_s[2 * r + 1])?;
        if lo > hi {
            return Err(format!("reversed certbox interval in {}", npz_path.display()));
        }
        outer[idx] = (lo, hi);
        seen[idx] = true;
    }
    if !seen.iter().all(|&b| b) {
        return Err(format!("incomplete 55-pair certbox in {}", npz_path.display()));
    }

    let pair = if let Some(pa) = map.get("pair") {
        let ps = pa.as_i32_slice()?;
        if ps.len() == 2 {
            Some(sort_pair(ps[0] as usize, ps[1] as usize))
        } else {
            None
        }
    } else {
        None
    };
    let sense = if let Some(sa) = map.get("sense") {
        Some(sa.first_string()?)
    } else {
        None
    };

    Ok(CertBoxMeta { outer, pair, sense })
}

/// Verify that `outer` (the `.npz` certificate's stored binary64 box) contains `phys` (`[a/Q, b/Q]`).
pub fn assert_cert_covers(outer: &[(Rat, Rat); 55], phys: &Box55, ctx: &str) -> Result<(), String> {
    let qb = q_big();
    for i in 0..55 {
        let a_rat = Rat::new(BigInt::from(phys[i].0), qb.clone());
        let b_rat = Rat::new(BigInt::from(phys[i].1), qb.clone());
        if outer[i].0 > a_rat || outer[i].1 < b_rat {
            return Err(format!(
                "certbox fails to cover physical box at {:?} in {ctx}: cert=[{}, {}] vs box=[{a_rat}, {b_rat}]",
                ALL_PAIRS[i], outer[i].0, outer[i].1
            ));
        }
    }
    Ok(())
}
