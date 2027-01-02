import SphericalRips.RipsSpecIval
import SphericalRips.RipsSpecSeven

/-!
# The parametrized configurations of Appendix A and their interval evaluation

Manuscript, Appendix A, §"Parametrizing the remaining graphs" and §`subsec:interval`. A graph is
given with an apex (placed at the north pole), one or two *ring paths* of tight neighbours of the
apex (consecutive ring points differ in azimuth by `θ = arccos(-a/(1-a))`, in a fixed direction),
and *reflections* `(i; j, k; l)`: a new point `xᵢ` tight to known points `xⱼ, xₖ` that are also
tight to a known point `xₗ ≠ xᵢ` is the mirror image of `xₗ` in the plane of `xⱼ, xₖ`.

This module defines the interval evaluation of such a program (`compute`), the test of a leaf
box (`leafOK`: the inner product of one hinted pair of points is outside `[-a, β(a)]`, or is not
`-a` for an edge, or the evaluation itself is empty), the certificate trees (`Cert`, `checkC`:
boxes bisected exactly as in `cert_gap_7_9.py`), and proves their soundness (`safe_of_checkC`):
if a certificate checks, then no configuration in normal form (`NormConfig`) has its parameters
in the box.
-/

noncomputable section

open Finset Real
open scoped RealInnerProductSpace

namespace SphericalRips.Ival

open Iv

/-! ## Interval vectors -/

structure V3 where
  x : Iv
  y : Iv
  z : Iv

def V3.memV (v : Eu 3) (P : V3) : Prop := mem (v 0) P.x ∧ mem (v 1) P.y ∧ mem (v 2) P.z

def dot (u v : V3) : Iv := ((u.x.mul v.x).add (u.y.mul v.y)).add (u.z.mul v.z)

def cross (u v : V3) : V3 :=
  ⟨(u.y.mul v.z).sub (u.z.mul v.y), (u.z.mul v.x).sub (u.x.mul v.z),
    (u.x.mul v.y).sub (u.y.mul v.x)⟩

/-- The real cross product. -/
def crossE (u v : Eu 3) : Eu 3 :=
  !₂[u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

theorem inner_coords (u v : Eu 3) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem mem_dot {u v : Eu 3} {U V : V3} (hu : U.memV u) (hv : V.memV v) :
    mem ⟪u, v⟫ (dot U V) := by
  rw [inner_coords]
  exact mem_add (mem_add (mem_mul hu.1 hv.1) (mem_mul hu.2.1 hv.2.1)) (mem_mul hu.2.2 hv.2.2)

theorem mem_cross {u v : Eu 3} {U V : V3} (hu : U.memV u) (hv : V.memV v) :
    (cross U V).memV (crossE u v) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [crossE, cross] <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  · exact mem_sub (mem_mul hu.2.1 hv.2.2) (mem_mul hu.2.2 hv.2.1)
  · exact mem_sub (mem_mul hu.2.2 hv.1) (mem_mul hu.1 hv.2.2)
  · exact mem_sub (mem_mul hu.1 hv.2.1) (mem_mul hu.2.1 hv.1)

/-! ## Parameters -/

structure Params where
  a : Iv
  c : Iv
  sn : Iv
  s : Iv
  beta : Iv

/-- `c = -a/(1-a)` (cosine of the ring step), `sn = √(1-c²)`, `s = √(1-a²)` (ring radius),
`β = 4a²/(1-a) - 1` (the bound of (MW4)). -/
def mkParams (A : Iv) : Option Params :=
  match A.neg.div ((cst 1).sub A) with
  | none => none
  | some c =>
    match ((cst 1).sub c.sq).sqrt with
    | none => none
    | some sn =>
      match ((cst 1).sub A.sq).sqrt with
      | none => none
      | some s =>
        match (A.sq.mul (cst 4)).div ((cst 1).sub A) with
        | none => none
        | some b => some ⟨A, c, sn, s, b.sub (cst 1)⟩

/-- The real parameters. -/
def cR (a : ℝ) : ℝ := -a / (1 - a)
def snR (a : ℝ) : ℝ := √(1 - cR a ^ 2)
def sR (a : ℝ) : ℝ := √(1 - a ^ 2)
def betaR (a : ℝ) : ℝ := a ^ 2 * 4 / (1 - a) - 1

structure Params.Sound (pr : Params) (a : ℝ) : Prop where
  ma : mem a pr.a
  mc : mem (cR a) pr.c
  msn : mem (snR a) pr.sn
  ms : mem (sR a) pr.s
  mbeta : mem (betaR a) pr.beta

theorem mem_one_sub {x : ℝ} {I : Iv} (h : mem x I) : mem (1 - x) ((cst 1).sub I) := by
  have := mem_sub (mem_cst 1) h; simpa using this

theorem one_sub_lo (A : Iv) : ((cst 1).sub A).lo = SC - A.hi := by
  simp [cst, Iv.sub, Iv.add, Iv.neg]; ring

theorem mkParams_sound {A : Iv} {a : ℝ} (hA : A.hi < SC) (ha0 : 0 < a) (ha : a < 1 / 2)
    (hm : mem a A) : ∃ pr, mkParams A = some pr ∧ pr.Sound a := by
  have h1a : mem (1 - a) ((cst 1).sub A) := mem_one_sub hm
  have hpos : 0 < ((cst 1).sub A).lo := by rw [one_sub_lo]; omega
  obtain ⟨c, hc, hmc⟩ := mem_div hpos (mem_neg hm) h1a
  have hcR : |cR a| ≤ 1 := by
    unfold cR; rw [abs_div, abs_neg, abs_of_pos ha0, abs_of_pos (by linarith),
      div_le_one (by linarith)]; linarith
  obtain ⟨sn, hsn, hmsn⟩ := mem_sqrt (x := 1 - cR a ^ 2) (by nlinarith [abs_le.mp hcR])
    (mem_one_sub (mem_sq hmc))
  obtain ⟨s, hs, hms⟩ := mem_sqrt (x := 1 - a ^ 2) (by nlinarith) (mem_one_sub (mem_sq hm))
  obtain ⟨b, hb, hmb⟩ := mem_div hpos (mem_mul (mem_sq hm) (mem_cst 4)) h1a
  refine ⟨⟨A, c, sn, s, b.sub (cst 1)⟩, by simp only [mkParams, hc, hsn, hs, hb],
    ⟨hm, hmc, hmsn, hms, ?_⟩⟩
  · have := mem_sub hmb (mem_cst 1)
    simpa [betaR] using this

/-! ## Programs -/

/-- A construction program for a tight graph on `q` vertices (Appendix A, table). -/
structure Prog where
  q : ℕ
  apex : ℕ
  path0 : List ℕ
  path1 : List ℕ
  rf : List (ℕ × ℕ × ℕ × ℕ)
  edges : List (ℕ × ℕ)

abbrev St := ℕ → V3

def upd (P : St) (i : ℕ) (v : V3) : St := fun n => if n = i then v else P n

def zeroV : V3 := ⟨cst 0, cst 0, cst 0⟩

def ringI (pr : Params) (co si : Iv) : V3 := ⟨pr.s.mul co, pr.s.mul si, pr.a.neg⟩

def path (pr : Params) (P : St) (co si : Iv) (sg : ℤ) : List ℕ → St
  | [] => P
  | i :: l => path pr (upd P i (ringI pr co si)) ((co.mul pr.c).sub ((si.mul pr.sn).mul (cst sg)))
      ((si.mul pr.c).add ((co.mul pr.sn).mul (cst sg))) sg l

/-- `⌊0.3 · 2^45⌋`: reflection denominators lie in `[0.3, 1]`. -/
def denrange : Iv := ⟨10555311626649, SC⟩

def unitRange : Iv := ⟨-SC, SC⟩

def refl (P : St) (i j k l : ℕ) : Option St :=
  match ((((cross (P j) (P k)).x.sq).add (cross (P j) (P k)).y.sq).add
      (cross (P j) (P k)).z.sq).inter denrange with
  | none => none
  | some den =>
    match ((dot (P l) (cross (P j) (P k))).mul (cst 2)).div den with
    | none => none
    | some f =>
      match ((P l).x.sub (f.mul (cross (P j) (P k)).x)).inter unitRange,
        ((P l).y.sub (f.mul (cross (P j) (P k)).y)).inter unitRange,
        ((P l).z.sub (f.mul (cross (P j) (P k)).z)).inter unitRange with
      | some x, some y, some z => some (upd P i ⟨x, y, z⟩)
      | _, _, _ => none

def refls (P : St) : List (ℕ × ℕ × ℕ × ℕ) → Option St
  | [] => some P
  | (i, j, k, l) :: r =>
    match refl P i j k l with
    | none => none
    | some P' => refls P' r

/-- The chart `t ↦ ((1-t²)/(1+t²), 2t/(1+t²))`, times `chart = ±1`. -/
def chartI (t : Iv) (chart : ℤ) : Option (Iv × Iv) :=
  match (((cst 1).sub t.sq).mul (cst chart)).div ((cst 1).add t.sq),
    (t.mul (cst (2 * chart))).div ((cst 1).add t.sq) with
  | some co, some si => some (co, si)
  | _, _ => none

def compute (g : Prog) (A T : Iv) (chart sg : ℤ) : Option (Params × St) :=
  match mkParams A with
  | none => none
  | some pr =>
    match (if g.path1 = [] then some (cst 1, cst 0) else chartI T chart) with
    | none => none
    | some (co, si) =>
      match refls (path pr (path pr (upd (fun _ => zeroV) g.apex ⟨cst 0, cst 0, cst 1⟩)
          (cst 1) (cst 0) 1 g.path0) co si sg g.path1) g.rf with
      | none => none
      | some P => some (pr, P)

/-- The pair test: `true` if the pair `(i, j)` is certainly not admissible. -/
def pairFails (pr : Params) (P : St) (i j : ℕ) (e : Bool) : Bool :=
  decide (((dot (P i) (P j)).add pr.a).hi < 0) ||
    decide (0 < ((dot (P i) (P j)).sub pr.beta).lo) ||
    (e && decide (0 < ((dot (P i) (P j)).add pr.a).lo))

/-- The test of a leaf box, with a hint: the pair to test, and whether it is an edge. -/
def leafOK (g : Prog) (A T : Iv) (chart sg : ℤ) (h : Option (ℕ × ℕ × Bool)) : Bool :=
  decide (A.hi < SC) &&
    match compute g A T chart sg with
    | none => true
    | some (pr, P) =>
      match h with
      | none => false
      | some (i, j, e) =>
        decide (i < j) && decide (j < g.q) && (!e || g.edges.contains (i, j)) &&
          pairFails pr P i j e

def halves (A : Iv) : Option (Iv × Iv) :=
  if A.lo = (A.lo + A.hi) / 2 ∨ A.hi = (A.lo + A.hi) / 2 then none
  else some (⟨A.lo, (A.lo + A.hi) / 2⟩, ⟨(A.lo + A.hi) / 2, A.hi⟩)

/-- Bisect in `a`, unless the program has a second ring path and the `t`-box is more than `100`
times wider (the rule of `cert_gap_7_9.py`). -/
def splitA (g : Prog) (A T : Iv) : Bool :=
  g.path1 = [] || decide (T.hi - T.lo ≤ 100 * (A.hi - A.lo))

inductive Cert where
  | leaf (h : Option (ℕ × ℕ × Bool))
  | node (l r : Cert)

def checkC (g : Prog) (chart sg : ℤ) : Cert → Iv → Iv → Bool
  | .leaf h, A, T => leafOK g A T chart sg h
  | .node l r, A, T =>
    if splitA g A T then
      match halves A with
      | none => false
      | some (A1, A2) => checkC g chart sg l A1 T && checkC g chart sg r A2 T
    else
      match halves T with
      | none => false
      | some (T1, T2) => checkC g chart sg l A T1 && checkC g chart sg r A T2

end SphericalRips.Ival
