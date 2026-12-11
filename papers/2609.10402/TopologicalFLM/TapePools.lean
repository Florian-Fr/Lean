module

public import TopologicalFLM.TapeGrid
public import TopologicalFLM.TapeExpansion
public import TopologicalFLM.RingProgram

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine
open TopComb

open Function TapeMachine.Bound
abbrev Col (F : Type) := List F
abbrev Columns (F : Type) := List (Col F)
abbrev DataBoard (F : Type) := Label × Board (Col F)
abbrev Indices (A : Type) := (A × ℕ) × ℕ
abbrev Factors (A F : Type) := (Indices A × Col F) × Col F
/-- Standard polynomial-time routines on explicitly listed faces and
ordinary coordinate spaces over one fixed finite field. The record has
no operations involving a generated subalgebra. -/
structure LinearKit (F : Type) [Wire F] where
  scalar : Function.Injective (enc (A := F))
  ambient : Raw → Label
  ops : Label → Ops F (Col F)
  build : Poly ambient
  unit : Poly (fun x => (ops x).one)
  basis : Poly (fun x : Label × ℕ => (ops x.1).atoms x.2)
  product : Poly (fun x : Factors Label F => (ops x.1.1.1.1).times x.1.1.1.2 x.1.1.2 x.1.2 x.2)
  eliminate : Poly (fun x : (Label × ℕ) × Columns F => (ops x.1.1).thin x.1.2 x.2)
  express : Poly (fun x : ((Label × ℕ) × Columns F) × Col F =>
    List.ofFn ((ops x.1.1.1).solve x.1.1.2 x.1.2 x.2))
  rank (t : Label) (d : ℕ) (s : Columns F) :
    let l := (ops t).thin d s
    l.length ≤ size t ∧ ∀ v ∈ l,v.length ≤ size t

variable {F A : Type} [Wire F] [Wire A] (t : LinearKit F)
variable {q : A → Label} {a b : A → ℕ} {u v : A → Col F} {s : A → Columns F}
theorem prod_poly (h : Poly q) (ha : Poly a) (hb : Poly b) (hu : Poly u) (hv : Poly v) :
    Poly (fun x => (t.ops (q x)).times (a x) (b x) (u x) (v x)) :=
  t.product.comp ((((h.pair ha).pair hb).pair hu).pair hv)
theorem solve_poly (h : Poly q) (ha : Poly a) (hs : Poly s) (hv : Poly v) :
    Poly (fun x => List.ofFn ((t.ops (q x)).solve (a x) (s x) (v x))) :=
  t.express.comp (((h.pair ha).pair hs).pair hv)
theorem prev_poly (ha : Poly a) : Poly (fun x => previous (a x)) :=
  ((ha.minus (fixed 1)).chooseLE (fixed 1) (fixed 1) (ha.minus (fixed 1))).congr (by
    intro x;unfold previous;split_ifs <;> omega)
theorem seed_poly (r : ℕ) (h : Poly q) (ha : Poly a) (hb : Poly b) :
    Poly (fun x => (t.ops (q x)).seed r (a x) (b x)) := by
  have ht := hb.chooseZero (t.unit.comp h).single (hb.chooseLE (fixed r) (t.basis.comp (h.pair hb)) (fixed []))
  exact (ha.chooseEQ (fixed 1) ht (fixed [])).congr (by simp [Ops.seed])

/-- Enumerate all pairs of columns from two grid cells. -/
theorem pairs_poly {g : A → Board (Col F)} {k : A → ℕ} (h : Poly q) (hg : Poly g)
    (hk : Poly k) (ha : Poly a) (hb : Poly b) :
    Poly (fun x => (fetch (g x) (k x) (a x)).flatMap fun v =>
      (fetch (g x) 1 (b x)).map fun w => (t.ops (q x)).times (a x) (b x) v w) := by
  have bd := prod_poly t (h.comp (left.fst (A := A) (B := Col F) (E := (A × Col F) × Col F)))
    (ha.comp left.fst) (hb.comp left.fst) left.snd right
  exact (hg.fetch hk ha).flat (((hg.fetch (fixed 1) hb).comp left).map bd)
theorem range_poly {g : A → Board (Col F)} {k : A → ℕ} (h : Poly q) (hg : Poly g)
    (hk : Poly k) (ha : Poly a) (hb : Poly b) :
    Poly (fun x => if a x = 0 ∨ k x = 0 then [] else
      (fetch (g x) (previous (k x)) (a x)).flatMap fun v =>
      (fetch (g x) 1 (b x)).map fun w => (t.ops (q x)).times (a x) (b x) v w) := by
  have j := pairs_poly t h hg (prev_poly hk) ha hb
  exact (ha.chooseZero (fixed []) (hk.chooseZero (fixed []) j)).congr (by intro x;split_ifs <;> simp_all)
theorem pool_poly {g : A → Board (Col F)} (r : ℕ) (h : Poly q) (hg : Poly g) (ha : Poly a) (hb : Poly b) :
    Poly (fun x => (t.ops (q x)).pool r (g x).grid (a x) (b x)) := by
  have u := range_poly t (h.comp left) (hg.comp left) (ha.comp left) right ((hb.comp left).minus right)
  exact (seed_poly t r h ha hb).join (hb.ranges.flat u)

def update (r : ℕ) (x : DataBoard F) := (x.1,board x.2.d fun k d =>
  (t.ops x.1).thin d ((t.ops x.1).pool r x.2.grid k d))
theorem thin_poly (h : Poly q) (ha : Poly a) (hs : Poly s) :
    Poly (fun x => (t.ops (q x)).thin (a x) (s x)) :=
  t.eliminate.comp ((h.pair ha).pair hs)

theorem upd_col (r : ℕ) (h : Poly q) {g : A → Board (Col F)} (hg : Poly g) (ha : Poly a) (hb : Poly b) :
    Poly (fun x => (t.ops (q x)).thin (b x) ((t.ops (q x)).pool r (g x).grid (a x) (b x))) :=
  thin_poly t h hb (pool_poly t r h hg ha hb)

theorem update_poly (r : ℕ) : Poly (update t r) := by
  have col : Poly (fun x : Indices (DataBoard F) => (t.ops x.1.1.1).thin x.2
      ((t.ops x.1.1.1).pool r x.1.1.2.grid x.1.2 x.2)) :=
    upd_col t r (A := Indices (DataBoard F)) (g := fun x => x.1.1.2) (q := fun x => x.1.1.1)
      (a := fun x => x.1.2) (b := fun x => x.2) left.fst.fst left.fst.snd left.snd right
  have hp : Poly (fun x : DataBoard F => x.2.d) := right.dim
  have hq := hp.board col
  have hpair := (left (A := Label) (B := Board (Col F))).pair hq
  exact hpair
end TopologicalFLM.Algorithms.TapeMachine
