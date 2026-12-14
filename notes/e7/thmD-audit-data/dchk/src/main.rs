// dchk: independent checker for Theorem D / D+ / D-infinity certificates (Brief 146).
// Written from section 1 of notes/fable-breakthrough.md only (statements), not from the report's code.
// Exact arithmetic: mode "i128" (every operation checked; any overflow aborts) or "big" (num-bigint).
//
// Usage: dchk [--big] FILE        (format detected from the N line: plain / "enlarge" / "limit")
//
// Model (section 1.3/1.4). N = 3^s * prod p_i^{s_i}. A fibre x = v + 3x' is Z/(N/3) with coordinates
//   0 = hub' (size 3^{s-1}),  i >= 1: p_i^{s_i}.
// Base classes: every d | M, d > 1 (3 does not divide d): exponent vector (0, e_1..e_k), in both fibres.
// Splittable: m = 3^t d, t >= 1, m != 3: in its fibre a class with exponents (t-1, e_1..e_k).
// A class with fibre exponents f has index set {i : f_i > 0} and blocks_T = prod_{i in T} q_i / p_i^{f_i}.
// Limit mode: q_0 = 2*3^a, q_i = (p_i - 1) p_i^{c_i}; real classes have f_0 <= a, f_i <= c_i; tails per index set.
use num_bigint::BigInt;
use std::collections::HashMap;
use std::io::{BufRead, BufReader};

trait Rg: Clone {
    fn fi(x: i128) -> Self;
    fn ad(&self, o: &Self) -> Self;
    fn sb(&self, o: &Self) -> Self;
    fn ml(&self, o: &Self) -> Self;
    fn pos(&self) -> bool;
    fn lt(&self, o: &Self) -> bool;
    fn show(&self) -> String;
}
#[derive(Clone, Debug)]
struct I(i128);
impl Rg for I {
    fn fi(x: i128) -> Self { I(x) }
    fn ad(&self, o: &Self) -> Self { I(self.0.checked_add(o.0).expect("OVERFLOW add")) }
    fn sb(&self, o: &Self) -> Self { I(self.0.checked_sub(o.0).expect("OVERFLOW sub")) }
    fn ml(&self, o: &Self) -> Self { I(self.0.checked_mul(o.0).expect("OVERFLOW mul")) }
    fn pos(&self) -> bool { self.0 > 0 }
    fn lt(&self, o: &Self) -> bool { self.0 < o.0 }
    fn show(&self) -> String { self.0.to_string() }
}
impl Rg for BigInt {
    fn fi(x: i128) -> Self { BigInt::from(x) }
    fn ad(&self, o: &Self) -> Self { self + o }
    fn sb(&self, o: &Self) -> Self { self - o }
    fn ml(&self, o: &Self) -> Self { self * o }
    fn pos(&self) -> bool { self.sign() == num_bigint::Sign::Plus }
    fn lt(&self, o: &Self) -> bool { self < o }
    fn show(&self) -> String { self.to_string() }
}

#[derive(Clone)]
struct Cls {
    f: Vec<u32>, // fibre exponents per coordinate
    mask: usize,
}

#[derive(PartialEq, Clone, Copy)]
enum Mode { Plain, Enl, Limit }

struct Sys {
    k: usize,         // coordinates (hub' + primes)
    p: Vec<i128>,     // prime of each coordinate (3 for hub')
    q: Vec<i128>,     // size (scaled units in limit mode)
    base: Vec<Cls>,
    btail: Vec<(usize, i128)>,
    split: Vec<Cls>,
    stail: Vec<(usize, i128)>,
    mode: Mode,
}

fn ipow(b: i128, e: u32) -> i128 { let mut r: i128 = 1; for _ in 0..e { r = r.checked_mul(b).expect("pow overflow"); } r }

impl Sys {
    fn blocks(&self, c: &Cls, t: usize) -> i128 {
        // blocks on enlarged index set t (subset of c.mask)
        let mut r: i128 = 1;
        for i in 0..self.k { if t >> i & 1 == 1 { let d = ipow(self.p[i], c.f[i]); assert!(self.q[i] % d == 0); r = r.checked_mul(self.q[i] / d).unwrap(); } }
        r
    }
}

// build the system from the N line. primes[0] must be 3.
fn build(primes: &[i128], ex: &[u32], mode: Mode, minmod: i128) -> Sys {
    let k = primes.len();
    assert!(primes[0] == 3);
    let mut p = primes.to_vec();
    p[0] = 3;
    let mut q = vec![0i128; k];
    if mode == Mode::Limit {
        q[0] = 2 * ipow(3, ex[0]);
        for i in 1..k { q[i] = (primes[i] - 1) * ipow(primes[i], ex[i]); }
    } else {
        q[0] = ipow(3, ex[0] - 1);
        for i in 1..k { q[i] = ipow(primes[i], ex[i]); }
    }
    // enumerate d over exponents of primes 1..k
    let mut ds: Vec<Vec<u32>> = vec![vec![]];
    for i in 1..k {
        let mut nd = vec![];
        for d in &ds { for e in 0..=ex[i] { let mut d2 = d.clone(); d2.push(e); nd.push(d2); } }
        ds = nd;
    }
    let val = |t: u32, d: &Vec<u32>| -> i128 { let mut r = ipow(3, t); for i in 1..k { r = r.saturating_mul(ipow(primes[i], d[i - 1]).min(i128::MAX / 4)); } r };
    let mk = |f: &Vec<u32>| -> usize { let mut m = 0; for i in 0..k { if f[i] > 0 { m |= 1 << i; } } m };
    let mut base = vec![];
    let mut split = vec![];
    let tmax = if mode == Mode::Limit { ex[0] + 1 } else { ex[0] };
    for d in &ds {
        let dn = d.iter().any(|&e| e > 0);
        if dn && (mode == Mode::Limit || val(0, d) >= minmod) {
            let mut f = vec![0u32]; f.extend(d.iter());
            base.push(Cls { mask: mk(&f), f });
        }
        for t in 1..=tmax {
            if t == 1 && !dn { continue; }
            if mode != Mode::Limit && val(t, d) < minmod { continue; }
            let mut f = vec![t - 1]; f.extend(d.iter());
            split.push(Cls { mask: mk(&f), f });
        }
    }
    let mut btail = vec![];
    let mut stail = vec![];
    if mode == Mode::Limit {
        let full_p = ((1usize << k) - 1) & !1;
        let mut kk = full_p;
        loop {
            // kk: subset of prime coordinates (bit 0 excluded)
            let mut a: i128 = 1; let mut b: i128 = 1;
            for i in 1..k { if kk >> i & 1 == 1 { let pc = ipow(primes[i], ex[i]); a = a.checked_mul(pc).unwrap(); b = b.checked_mul(pc - 1).unwrap(); } }
            if kk != 0 { btail.push((kk, a - b)); stail.push((kk, a - b)); }
            let h = ipow(3, ex[0]);
            stail.push((kk | 1, h.checked_mul(a).unwrap() - (h - 1).checked_mul(b).unwrap()));
            if kk == 0 { break; }
            kk = (kk - 1) & full_p;
        }
    }
    Sys { k, p, q, base, btail, split, stail, mode }
}

struct Fib<T: Rg> { al: Vec<T>, g: Vec<T>, ok: bool }

fn gtab<T: Rg>(al: &[T], q: &[T], k: usize) -> Vec<T> {
    let full = (1usize << k) - 1;
    let mut g: Vec<T> = vec![T::fi(0); full + 1];
    g[0] = T::fi(1);
    for s in 1..=full {
        let lo = s & s.wrapping_neg();
        let i = lo.trailing_zeros() as usize;
        let rest = s ^ lo;
        let mut v = q[i].sb(&al[lo]).ml(&g[rest]);
        let mut j = rest;
        while j != 0 {
            let a = &al[j | lo];
            v = v.sb(&a.ml(&g[rest ^ j]));
            j = (j - 1) & rest;
        }
        g[s] = v;
    }
    g
}

struct Ck<T: Rg> { sys: Sys, qt: Vec<T>, full: usize, nodes: u64, leaves: u64, tl: u64, al: u64, a1check: u64 }

impl<T: Rg> Ck<T> {
    fn add(&mut self, fb: &mut Fib<T>, mask: usize, w: i128) {
        // single step (R4): F_new = F - w * G[V\B]  (A1), then recompute and cross-check
        let fnew = fb.g[self.full].sb(&T::fi(w).ml(&fb.g[self.full ^ mask]));
        fb.al[mask] = fb.al[mask].ad(&T::fi(w));
        fb.g = gtab(&fb.al, &self.qt, self.sys.k);
        let f = &fb.g[self.full];
        assert!(!fnew.lt(f) && !f.lt(&fnew), "A1 identity failed");
        self.a1check += 1;
        fb.ok = fb.ok && f.pos();
    }
    fn root(&mut self) -> Fib<T> {
        let n = self.full + 1;
        let mut fb = Fib { al: vec![T::fi(0); n], g: vec![], ok: true };
        fb.g = gtab(&fb.al, &self.qt, self.sys.k);
        let base = self.sys.base.clone();
        for c in &base { let w = self.sys.blocks(c, c.mask); self.add(&mut fb, c.mask, w); }
        let bt = self.sys.btail.clone();
        for (m, w) in bt { self.add(&mut fb, m, w); }
        fb
    }
    // (T) leaf. enl = per-class cheapest enlargement (D+).
    fn tleaf(&self, f1: &Fib<T>, f2: &Fib<T>, a: i128, b: i128, und: &[bool]) -> bool {
        if !(0 <= a && a <= b && b > 0) { return false; }
        if !(f1.ok && f2.ok) { return false; }
        let (ta, tb) = (T::fi(a), T::fi(b - a));
        let full = self.full;
        let rhs = ta.ml(&f1.g[full]).ad(&tb.ml(&f2.g[full]));
        let mut lhs = T::fi(0);
        let mx = |x: T, y: T| if x.lt(&y) { y } else { x };
        if self.sys.mode == Mode::Enl {
            for (ci, c) in self.sys.split.iter().enumerate() {
                if !und[ci] { continue; }
                let mut best: [Option<T>; 2] = [None, None];
                let mut t = c.mask;
                while t != 0 {
                    let bl = T::fi(self.sys.blocks(c, t));
                    for v in 0..2 {
                        let g = if v == 0 { &f1.g } else { &f2.g };
                        let cst = bl.ml(&g[full ^ t]);
                        best[v] = Some(match best[v].take() { None => cst, Some(o) => if cst.lt(&o) { cst } else { o } });
                    }
                    t = (t - 1) & c.mask;
                }
                let [c1, c2] = best;
                lhs = lhs.ad(&mx(ta.ml(&c1.unwrap()), tb.ml(&c2.unwrap())));
            }
        } else {
            let mut u: HashMap<usize, i128> = HashMap::new();
            for (ci, c) in self.sys.split.iter().enumerate() {
                if und[ci] { *u.entry(c.mask).or_insert(0) += self.sys.blocks(c, c.mask); }
            }
            for &(m, w) in &self.sys.stail { *u.entry(m).or_insert(0) += w; }
            for (m, w) in u {
                let x = ta.ml(&f1.g[full ^ m]);
                let y = tb.ml(&f2.g[full ^ m]);
                lhs = lhs.ad(&T::fi(w).ml(&mx(x, y)));
            }
        }
        lhs.lt(&rhs)
    }
    // (A) leaf: fibre + all undecided (with given enlargements in D+) stays in SR
    fn aleaf(&mut self, f: &Fib<T>, und: &[bool], enl: Option<&HashMap<usize, usize>>) -> bool {
        if !f.ok { return false; }
        let mut fb = Fib { al: f.al.clone(), g: f.g.clone(), ok: true };
        let sp = self.sys.split.clone();
        for (ci, c) in sp.iter().enumerate() {
            if !und[ci] { continue; }
            let t = match enl { None => c.mask, Some(h) => { let t = *h.get(&ci).expect("A leaf misses a class"); assert!(t != 0 && t & !c.mask == 0); t } };
            let w = self.sys.blocks(c, t);
            self.add(&mut fb, t, w);
            if !fb.ok { return false; }
        }
        let st = self.sys.stail.clone();
        for (m, w) in st { self.add(&mut fb, m, w); if !fb.ok { return false; } }
        if let Some(h) = enl { let n = und.iter().filter(|&&x| x).count(); assert!(h.len() == n, "A leaf lists extra classes"); }
        true
    }
}

enum Node { Leaf(String, Vec<String>), Br(usize, usize, usize, Box<Node>, Box<Node>) }

fn parse_pre(it: &mut dyn Iterator<Item = Vec<String>>) -> Node {
    let t = it.next().expect("truncated tree");
    if t[0] == "B" {
        let c: usize = t[1].parse().unwrap();
        let (m1, m2) = if t.len() >= 4 { (t[2].parse().unwrap(), t[3].parse().unwrap()) } else { (0, 0) };
        let l = parse_pre(it);
        let r = parse_pre(it);
        Node::Br(c, m1, m2, Box::new(l), Box::new(r))
    } else { Node::Leaf(t[0].clone(), t[1..].to_vec()) }
}

// plain format: leaves with full paths -> tree
fn build_paths(leaves: Vec<(Vec<String>, Vec<(usize, u8)>)>, d: usize) -> Node {
    if leaves.len() == 1 && leaves[0].1.len() == d {
        let (h, _) = leaves.into_iter().next().unwrap();
        return Node::Leaf(h[0].clone(), h[1..3].to_vec());
    }
    assert!(leaves.iter().all(|l| l.1.len() > d), "leaf is a prefix of another (incomplete/ambiguous tree)");
    let c = leaves[0].1[d].0;
    assert!(leaves.iter().all(|l| l.1[d].0 == c), "siblings branch on different classes");
    let (mut a, mut b) = (vec![], vec![]);
    for l in leaves { match l.1[d].1 { 1 => a.push(l), 2 => b.push(l), _ => panic!("bad fibre") } }
    assert!(!a.is_empty() && !b.is_empty(), "missing branch: tree not complete");
    Node::Br(c, 0, 0, Box::new(build_paths(a, d + 1)), Box::new(build_paths(b, d + 1)))
}

fn walk<T: Rg>(ck: &mut Ck<T>, n: &Node, f1: &Fib<T>, f2: &Fib<T>, und: &mut Vec<bool>) -> Result<(), String> {
    ck.nodes += 1;
    match n {
        Node::Br(c, m1, m2, l, r) => {
            let c = *c;
            if c >= und.len() || !und[c] { return Err(format!("branch on decided/unknown class {}", c)); }
            und[c] = false;
            let cl = ck.sys.split[c].clone();
            for (v, ch) in [(1, l), (2, r)] {
                let t = if ck.sys.mode == Mode::Enl { if v == 1 { *m1 } else { *m2 } } else { cl.mask };
                if t == 0 || t & !cl.mask != 0 { return Err("bad enlargement mask".into()); }
                let w = ck.sys.blocks(&cl, t);
                if v == 1 {
                    let mut g = Fib { al: f1.al.clone(), g: f1.g.clone(), ok: f1.ok };
                    ck.add(&mut g, t, w);
                    walk(ck, ch, &g, f2, und)?;
                } else {
                    let mut g = Fib { al: f2.al.clone(), g: f2.g.clone(), ok: f2.ok };
                    ck.add(&mut g, t, w);
                    walk(ck, ch, f1, &g, und)?;
                }
            }
            und[c] = true;
            Ok(())
        }
        Node::Leaf(ty, args) => {
            ck.leaves += 1;
            if ty == "T" {
                let a: i128 = args[0].parse().unwrap(); let b: i128 = args[1].parse().unwrap();
                ck.tl += 1;
                if ck.tleaf(f1, f2, a, b, und) { Ok(()) } else { Err(format!("T leaf fails at node {}", ck.nodes)) }
            } else if ty == "A1" || ty == "A2" {
                ck.al += 1;
                let enl = if ck.sys.mode == Mode::Enl {
                    let mut h = HashMap::new();
                    let mut seen = false;
                    for a in args { if a == "|" { seen = true; continue; } if seen { let v: Vec<usize> = a.split(':').map(|x| x.parse().unwrap()).collect(); h.insert(v[0], v[1]); } }
                    Some(h)
                } else { None };
                let f = if ty == "A1" { f1 } else { f2 };
                if ck.aleaf(f, und, enl.as_ref()) { Ok(()) } else { Err(format!("A leaf fails at node {}", ck.nodes)) }
            } else { Err(format!("unknown leaf {}", ty)) }
        }
    }
}

fn run<T: Rg>(path: &str) -> Result<String, String> {
    let f = std::fs::File::open(path).map_err(|e| e.to_string())?;
    let mut lines = BufReader::new(f).lines().map(|l| l.unwrap().split_whitespace().map(String::from).collect::<Vec<String>>()).filter(|v| !v.is_empty());
    let h = lines.next().ok_or("empty")?;
    assert!(h[0] == "N");
    let mut primes = vec![]; let mut ex = vec![];
    let mut i = 1; let mut mode = Mode::Plain; let mut minmod: i128 = 2;
    while i < h.len() {
        if h[i] == "minmod" { minmod = h[i + 1].parse().unwrap(); i += 2; continue; }
        if h[i] == "enlarge" { mode = Mode::Enl; i += 1; continue; }
        if h[i] == "limit" { mode = Mode::Limit; i += 1; continue; }
        primes.push(h[i].parse::<i128>().unwrap()); ex.push(h[i + 1].parse::<u32>().unwrap()); i += 2;
    }
    if minmod != 2 { return Err(format!("minmod {} not supported here (moduli >= 2 only)", minmod)); }
    let sys = build(&primes, &ex, mode, minmod);
    // read class list; it must be exactly my enumeration of splittable (real) classes; map label -> my index
    let mut rest: Vec<Vec<String>> = vec![];
    let mut lab: HashMap<usize, usize> = HashMap::new();
    let mine: HashMap<Vec<u32>, usize> = sys.split.iter().enumerate().map(|(j, c)| { let mut e = c.f.clone(); e[0] += 1; (e, j) }).collect();
    for l in lines {
        if l[0] == "C" {
            let id: usize = l[1].parse().unwrap();
            let e: Vec<u32> = l[2..].iter().map(|x| x.parse().unwrap()).collect();
            let j = *mine.get(&e).ok_or(format!("certificate class {:?} is not a splittable divisor", e))?;
            if lab.insert(id, j).is_some() { return Err("duplicate class label".into()); }
        } else { rest.push(l); }
    }
    if lab.len() != sys.split.len() { return Err(format!("class list has {} classes, expected {}", lab.len(), sys.split.len())); }
    let mut labs: Vec<usize> = lab.values().cloned().collect(); labs.sort(); labs.dedup();
    if labs.len() != sys.split.len() { return Err("class labels not a bijection".into()); }
    // tree
    let tree = if mode == Mode::Plain {
        let mut lv = vec![];
        for l in rest {
            let d: usize = l[3].parse().unwrap();
            let p: Vec<(usize, u8)> = l[4..4 + d].iter().map(|x| { let v: Vec<usize> = x.split(':').map(|y| y.parse().unwrap()).collect(); (lab[&v[0]], v[1] as u8) }).collect();
            if l.len() != 4 + d { return Err("bad leaf line".into()); }
            lv.push((l[..3].to_vec(), p));
        }
        build_paths(lv, 0)
    } else {
        // relabel classes in B lines and A-leaf lists
        let rl: Vec<Vec<String>> = rest.into_iter().map(|mut l| {
            if l[0] == "B" { l[1] = lab[&l[1].parse::<usize>().unwrap()].to_string(); }
            if l[0] == "A1" || l[0] == "A2" { for x in l.iter_mut() { if x.contains(':') { let v: Vec<usize> = x.split(':').map(|y| y.parse().unwrap()).collect(); *x = format!("{}:{}", lab[&v[0]], v[1]); } } }
            l
        }).collect();
        let n = rl.len();
        let mut it = rl.into_iter();
        let t = parse_pre(&mut it);
        if it.next().is_some() { return Err(format!("trailing lines after tree ({} lines)", n)); }
        t
    };
    let full = (1usize << sys.k) - 1;
    let qt: Vec<T> = sys.q.iter().map(|&x| T::fi(x)).collect();
    let ns = sys.split.len(); let nb = sys.base.len();
    let mut ck = Ck { sys, qt, full, nodes: 0, leaves: 0, tl: 0, al: 0, a1check: 0 };
    let r = ck.root();
    if !r.ok { return Err("base load not in the Shearer region".into()); }
    let f0 = r.g[full].show();
    let mut und = vec![true; ns];
    let f1 = Fib { al: r.al.clone(), g: r.g.clone(), ok: true };
    walk(&mut ck, &tree, &f1, &r, &mut und)?;
    Ok(format!("VERIFIED nodes {} leaves {} (T {}, A {}) base {} split {} baseF {} A1-crosschecks {}", ck.nodes, ck.leaves, ck.tl, ck.al, nb, ns, f0, ck.a1check))
}

// Theorem B (whole space Z/N, all classes m | N, m > 1; optional BFF enlargement 3*p^j -> p^j) via (R4).
fn thm_b<T: Rg>(primes: &[i128], ex: &[u32], bff: bool) -> bool {
    let k = primes.len();
    let full = (1usize << k) - 1;
    let q: Vec<T> = (0..k).map(|i| T::fi(ipow(primes[i], ex[i]))).collect();
    let i3 = primes.iter().position(|&p| p == 3);
    let mut al: Vec<i128> = vec![0; full + 1];
    let mut ds: Vec<Vec<u32>> = vec![vec![]];
    for i in 0..k { let mut nd = vec![]; for d in &ds { for e in 0..=ex[i] { let mut d2 = d.clone(); d2.push(e); nd.push(d2); } } ds = nd; }
    for e in &ds {
        if e.iter().all(|&x| x == 0) { continue; }
        let mut m = 0usize; for i in 0..k { if e[i] > 0 { m |= 1 << i; } }
        if bff { if let Some(t) = i3 { if e[t] == 1 && (m & !(1 << t)).count_ones() == 1 { m &= !(1 << t); } } }
        let mut b: i128 = 1; for i in 0..k { if m >> i & 1 == 1 { b *= ipow(primes[i], ex[i] - e[i]); } }
        al[m] += b;
    }
    let mut cur: Vec<T> = vec![T::fi(0); full + 1];
    for m in 1..=full {
        if al[m] == 0 { continue; }
        cur[m] = T::fi(al[m]);
        let g = gtab(&cur, &q, k);
        if !g[full].pos() { return false; }
    }
    true
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() > 1 && a[1] == "--thmB" {
        // stdin: one n per line; factor, print n B0 B1
        use std::io::BufRead;
        for l in std::io::stdin().lock().lines() {
            let l = l.unwrap(); let n: i128 = l.trim().parse().unwrap();
            let (mut m, mut pr, mut ex) = (n, vec![], vec![]); let mut d: i128 = 2;
            while d * d <= m { if m % d == 0 { let mut e = 0; while m % d == 0 { m /= d; e += 1; } pr.push(d); ex.push(e); } d += 1; }
            if m > 1 { pr.push(m); ex.push(1); }
            let b0 = thm_b::<I>(&pr, &ex, false);
            let b1 = if b0 { true } else { thm_b::<I>(&pr, &ex, true) };
            println!("{} {} {}", n, b0 as u8, b1 as u8);
        }
        return;
    }
    let big = a.iter().any(|x| x == "--big");
    let path = a.iter().skip(1).find(|x| !x.starts_with("--")).expect("file");
    let t0 = std::time::Instant::now();
    let r = if big { run::<BigInt>(path) } else { run::<I>(path) };
    match r { Ok(s) => println!("{} {} [{}] {:.1}s", path, s, if big { "big" } else { "i128-checked" }, t0.elapsed().as_secs_f64()),
              Err(e) => { println!("{} REJECTED: {}", path, e); std::process::exit(1); } }
}
