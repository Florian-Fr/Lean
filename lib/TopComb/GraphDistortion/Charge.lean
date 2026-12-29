module

public import TopComb.GraphDistortion.Cuts
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel

/-!
# Local coboundaries and finite counting

A charge is read on sufficiently short pairs. Coboundaries telescope along a geodesic,
even if the potential is discontinuous.
-/

@[expose] public section
namespace TopComb.GraphDistortion
open Set Metric TauCeti GromovHyperbolic ENNReal

open Filter Topology

/-- A mod-two value on each ordered pair of points. -/
abbrev Charge (X : Type*) := X → X → ZMod 2

variable {X : Type*} [MetricSpace X] {U : Set X} {A B C : Charge X} {r : ℝ}

/-- Triangle identity below a scale. -/
def Cocycle (U : Set X) (r : ℝ) (A : Charge X) :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, dist x y < r → dist y z < r → dist x z < r →
    A x y + A y z = A x z

/-- A local difference on a subspace. -/
def ExactOn (U : Set X) (A : Charge X) :=
  ∃ b : X → ZMod 2, ∀ x ∈ U, ∀ᶠ y in 𝓝 x, y ∈ U → A x y = b x - b y

theorem Cocycle.sub (ha : Cocycle U r A) (hb : Cocycle U r B) :
    Cocycle U r (A - B) := by
  intro x hx y hy z hz hxy hyz hxz
  simp only [Pi.sub_apply,← ha x hx y hy z hz hxy hyz hxz,← hb x hx y hy z hz hxy hyz hxz]
  abel

theorem ExactOn.segment [IsGeodesicSpace X] {b : X → ZMod 2}
    (ha : Cocycle U r A) (hb : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, y ∈ U → A x y = b x - b y)
    {x y : X} (h : dist x y < r) (hu : ∀ z, dist x z + dist z y = dist x y → z ∈ U) :
    A x y = b x - b y := by
  obtain ⟨T,ht⟩ := exists_isSegment x y
  have sub : T ⊆ U := fun z hz => hu z (ht.dist_add_dist hz)
  have le {w} (hw : w ∈ T) : dist x w < r := by
    linarith [ht.dist_add_dist hw,dist_nonneg (x := w) (y := y)]
  let d := fun w => A x w + b w
  have he : d x = d y := by
    refine ht.isPreconnected.induction₂ (fun u v => d u = d v) ?_
      (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) ht.left_mem ht.right_mem
    intro u hu'
    obtain ⟨ε,hε,hh⟩ := Metric.eventually_nhds_iff.mp (hb u (sub hu'))
    refine mem_nhdsWithin_iff.mpr ⟨min ε r,lt_min hε ((dist_nonneg).trans_lt h),?_⟩
    rintro v ⟨hv,hv'⟩
    obtain ⟨hvε,hvr⟩ := lt_min_iff.mp (mem_ball.mp hv)
    have hh' := ha x (sub ht.left_mem) u (sub hu') v (sub hv') (le hu')
      (by rwa [dist_comm]) (le hv')
    change d u = d v
    dsimp [d]
    rw [← hh',hh hvε (sub hv')]
    abel
  have hxx := (hb x (sub ht.left_mem)).self_of_nhds (sub ht.left_mem)
  dsimp [d] at he
  rw [hxx,sub_self,zero_add] at he
  exact eq_sub_of_add_eq he.symm

/-- Gauge class on the whole space. -/
def charges (A : Charge X) : Set (Charge X) := {B | ExactOn univ (A - B)}

theorem charges_eq : charges A = charges B ↔ ExactOn univ (A - B) := by
  have aux {D F : Charge X} (h : ExactOn univ (D - F)) : charges F ⊆ charges D := by
    obtain ⟨b,hb⟩ := h
    rintro R ⟨c,hc⟩
    refine ⟨b+c,fun x hx => ?_⟩
    filter_upwards [hb x hx,hc x hx] with y hy hy' hyu
    have hp : D - R = D - F + (F - R) := by abel
    rw [hp,Pi.add_apply,Pi.add_apply,hy hyu,hy' hyu,Pi.add_apply,Pi.add_apply]
    abel
  constructor
  · intro e
    change B ∈ charges A
    rw [e]
    exact ⟨0,fun x _ => Eventually.of_forall fun y _ => by simp⟩
  · intro h
    refine Subset.antisymm (aux ?_) (aux h)
    obtain ⟨b,hb⟩ := h
    refine ⟨-b,fun x hx => ?_⟩
    filter_upwards [hb x hx] with y hy hyu
    rw [← neg_sub A B,Pi.neg_apply,Pi.neg_apply,hy hyu,Pi.neg_apply,Pi.neg_apply]
    abel

theorem finite_reflection {ι β : Type*} [Finite ι] {R T : ι → β}
    (ht : ∀ i j, R i = R j → T i = T j) (hr : range R ⊆ range T) :
    ∀ i j, T i = T j → R i = R j := by
  classical
  let := Fintype.ofFinite (range R)
  let := Fintype.ofFinite (range T)
  let g : range R → range T := fun x => rangeFactorization T x.property.choose
  have hg (i) : g (rangeFactorization R i) = rangeFactorization T i :=
    Subtype.ext (ht _ i (rangeFactorization R i).property.choose_spec)
  have sur : Function.Surjective g := by
    intro x
    obtain ⟨i,rfl⟩ := rangeFactorization_surjective x
    exact ⟨_,hg i⟩
  have inj := ((Fintype.bijective_iff_surjective_and_card g).mpr
    ⟨sur,le_antisymm (Fintype.card_le_of_injective (inclusion hr) (inclusion_injective hr))
      (Fintype.card_le_of_surjective g sur)⟩).1
  intro i j e
  exact congrArg Subtype.val (inj (show g (rangeFactorization R i) = g (rangeFactorization R j)
    by rw [hg,hg]; exact Subtype.ext e))

end TopComb.GraphDistortion
