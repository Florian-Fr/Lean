module

public import TopComb.BorsukUlam
public import TopComb.Index.Relations
public import TopComb.Index.GroupRelations
public import TopComb.Index.BoxComplex

@[expose] public section

/-!
# Using bounds on the ℤ/2-invariants

How bounds on the invariants of `Index/Invariants.lean` and `Index/Height.lean` give the statements
applications use, for a free ℤ/2-space `X`:

* **No equivariant maps**: `coind X > ind Y` (or `ht X > ht Y`) rules out equivariant maps
  `X → Y` (`Z2.isEmpty_equivariantMap_of_lt`, `Z2.isEmpty_equivariantMap_of_ind_lt_coind`,
  `Z2.isEmpty_equivariantMap_of_heightGE`).
* **Zeros of odd maps**: if `coind X ≥ d` or `ht X ≥ d`, every continuous odd `f : X → ℝ^d` has a
  zero (`Z2.CoindexGE.exists_zero`, `Z2.HeightGE.exists_zero`), and every continuous
  `f : X → ℝ^d` identifies a point with its image under `-1` (`Z2.CoindexGE.exists_eq_smul`,
  `Z2.HeightGE.exists_eq_smul`).
* **Lyusternik–Shnirelman–Borsuk**: if `coind X ≥ d` or `ht X ≥ d`, one of `d + 1` closed sets
  covering `X` contains an orbit (`Z2.CoindexGE.exists_mem_smul_mem`,
  `Z2.HeightGE.exists_mem_smul_mem`).
* **Volovikov**: for `r` a prime power and `conn X ≥ (r - 1) D - 1`, every continuous `𝔖_r`-map
  `X → W_r^{⊕D}` has a zero (`exists_zero_of_connGE_of_map_W`).
* **Box complexes**: `χ(G) ≥ coind B₀(G) + 1` and `χ(G) ≥ ht B₀(G) + 1`
  (`BoxComplex.succ_le_of_coindexGE`, `BoxComplex.succ_le_of_heightGE`,
  `BoxComplex.coindexGE_succ_le_chromaticNumber`).
-/

noncomputable section
open Set Topology
namespace TopComb.Z2

/-! ### Equivariant maps -/

section Maps

variable {X Y : Type*} [TopologicalSpace X] [MulAction ℤˣ X] [TopologicalSpace Y]
  [MulAction ℤˣ Y]

/-- **No equivariant maps from high coindex to low index.** -/
theorem isEmpty_equivariantMap_of_lt {m n : ℕ} (h₁ : CoindexGE X m) (h₂ : IndexLE Y n)
    (h : n < m) : IsEmpty (EquivariantMap ℤˣ X Y) :=
  ⟨fun f => by
    have := (h₁.map f).le_of_indexLE h₂
    omega⟩

theorem isEmpty_equivariantMap_of_ind_lt_coind [ContinuousConstSMul ℤˣ X]
    [ContinuousConstSMul ℤˣ Y] (h : ind Y < coind X) : IsEmpty (EquivariantMap ℤˣ X Y) :=
  ⟨fun f => (coind_le_of_equivariantMap f).trans coind_le_ind |>.not_gt h⟩

/-- **No equivariant maps from large height to small height.** -/
theorem isEmpty_equivariantMap_of_heightGE {X Y : Type} [TopologicalSpace X] [MulAction ℤˣ X]
    [TopologicalSpace Y] [MulAction ℤˣ Y] [T2Space Y] [ContinuousConstSMul ℤˣ Y]
    [IsCancelSMul ℤˣ Y] {m n : ℕ} (h₁ : HeightGE X m) (h₂ : HeightLE Y n) (h : n < m) :
    IsEmpty (EquivariantMap ℤˣ X Y) :=
  ⟨fun f => by
    have := (h₁.map f).le_of_heightLE h₂
    omega⟩

end Maps

/-! ### Zeros of odd maps -/

section Zeros

variable {X : Type*} [TopologicalSpace X] [MulAction ℤˣ X]

/-- An odd map to `ℝ^{k+1}` without zeros gives `ind X ≤ k`. -/
theorem indexLE_of_forall_ne_zero {k : ℕ} {f : X → Fin (k + 1) → ℝ} (hf : Continuous f)
    (hodd : ∀ x, f ((-1 : ℤˣ) • x) = -f x) (hz : ∀ x, f x ≠ 0) : IndexLE X k :=
  indexLE_of_coordinates (fun i x => f x i) (fun i => (continuous_apply i).comp hf)
    (fun i x => congrFun (hodd x) i) fun x => Function.ne_iff.mp (hz x)

/-- **Borsuk–Ulam for a space of coindex at least `d`**: every continuous odd map `X → ℝ^d` has a
zero; apply `BorsukUlam.exists_zero_of_odd` to its composite with an equivariant map from the
antipodal `d`-sphere. -/
theorem CoindexGE.exists_zero {d : ℕ} (h : CoindexGE X d) {f : X → Fin d → ℝ} (hf : Continuous f)
    (hodd : ∀ x, f ((-1 : ℤˣ) • x) = -f x) : ∃ x, f x = 0 := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨x, hx⟩ := BorsukUlam.exists_zero_of_odd le_rfl (hf.comp u.continuous) fun x => by
    simp only [Function.comp_apply, hu, hodd]
  exact ⟨u x, hx⟩

/-- Every continuous map `X → ℝ^d` on a space of coindex at least `d` agrees at some point and its
image under `-1`: the involution form `TopComb.CoindexGE.exists_eq`. -/
theorem CoindexGE.exists_eq_smul [ContinuousConstSMul ℤˣ X] {d : ℕ} (h : CoindexGE X d)
    {f : X → Fin d → ℝ} (hf : Continuous f) : ∃ x, f x = f ((-1 : ℤˣ) • x) :=
  TopComb.CoindexGE.exists_eq h hf

/-- `d + 2` closed sets covering `X`, none of which contains an orbit, give `ind X ≤ d`: the
distances to the first `d + 1` sets separate every orbit (`indexLE_of_closed_tests`). -/
theorem indexLE_of_closed_cover {E : Type*} [MetricSpace E] [MulAction ℤˣ E]
    [ContinuousConstSMul ℤˣ E] {d : ℕ} (S : Fin (d + 2) → Set E) (hc : ∀ i, IsClosed (S i))
    (hS : ∀ x, ∃ i, x ∈ S i) (hno : ∀ i x, x ∈ S i → (-1 : ℤˣ) • x ∉ S i) : IndexLE E d := by
  refine indexLE_of_closed_tests negOne involutive_neg_one_smul (fun i => S i.castSucc)
    (fun i => hc _) fun x => ?_
  obtain ⟨i, hi⟩ := hS x
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · exact ⟨j, Or.inl ⟨hi, hno _ x hi⟩⟩
  · obtain ⟨j, hj⟩ := hS ((-1 : ℤˣ) • x)
    rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
    · refine ⟨k, Or.inr ⟨hj, fun hx => hno _ x hx hj⟩⟩
    · exact (hno _ x hi hj).elim

/-- **Lyusternik–Shnirelman–Borsuk** for a space of coindex at least `d`: if `d + 1` closed sets
cover `X`, one of them contains a point and its image under `-1`. -/
theorem CoindexGE.exists_mem_smul_mem {E : Type*} [MetricSpace E] [MulAction ℤˣ E]
    [ContinuousConstSMul ℤˣ E] {d : ℕ} (h : CoindexGE E d) (S : Fin (d + 1) → Set E)
    (hc : ∀ i, IsClosed (S i)) (hS : ∀ x, ∃ i, x ∈ S i) :
    ∃ i x, x ∈ S i ∧ (-1 : ℤˣ) • x ∈ S i := by
  cases d with
  | zero =>
    obtain ⟨x⟩ := h.nonempty
    obtain ⟨i, hi⟩ := hS x
    obtain ⟨j, hj⟩ := hS ((-1 : ℤˣ) • x)
    exact ⟨i, x, hi, Subsingleton.elim (α := Fin 1) j i ▸ hj⟩
  | succ k =>
    by_contra! hno
    have := h.le_of_indexLE (indexLE_of_closed_cover S hc hS hno)
    omega

end Zeros

section HeightZeros

variable {X : Type} [TopologicalSpace X] [MulAction ℤˣ X]

/-- **Borsuk–Ulam for a space of height at least `d`**: every continuous odd map `X → ℝ^d` has a
zero. -/
theorem HeightGE.exists_zero {d : ℕ} (h : HeightGE X d) {f : X → Fin d → ℝ} (hf : Continuous f)
    (hodd : ∀ x, f ((-1 : ℤˣ) • x) = -f x) : ∃ x, f x = 0 := by
  cases d with
  | zero =>
    obtain ⟨x⟩ := h.nonempty
    exact ⟨x, Subsingleton.elim _ _⟩
  | succ k =>
    by_contra! hz
    have := h.le_of_indexLE (indexLE_of_forall_ne_zero hf hodd hz)
    omega

theorem HeightGE.exists_eq_smul {d : ℕ} (h : HeightGE X d) {f : X → Fin d → ℝ}
    (hf : Continuous f) : ∃ x, f x = f ((-1 : ℤˣ) • x) := by
  have := h.isQuotientCoveringMap.toContinuousConstSMul
  obtain ⟨x, hx⟩ := h.exists_zero (f := fun x => f x - f ((-1 : ℤˣ) • x))
    (hf.sub (hf.comp (continuous_const_smul _))) fun x => by simp [neg_one_smul_neg_one_smul]
  exact ⟨x, sub_eq_zero.mp hx⟩

/-- **Lyusternik–Shnirelman–Borsuk** for a space of height at least `d`. -/
theorem HeightGE.exists_mem_smul_mem {E : Type} [MetricSpace E] [MulAction ℤˣ E]
    {d : ℕ} (h : HeightGE E d) (S : Fin (d + 1) → Set E) (hc : ∀ i, IsClosed (S i))
    (hS : ∀ x, ∃ i, x ∈ S i) : ∃ i x, x ∈ S i ∧ (-1 : ℤˣ) • x ∈ S i := by
  have := h.isQuotientCoveringMap.toContinuousConstSMul
  cases d with
  | zero =>
    obtain ⟨x⟩ := h.nonempty
    obtain ⟨i, hi⟩ := hS x
    obtain ⟨j, hj⟩ := hS ((-1 : ℤˣ) • x)
    exact ⟨i, x, hi, Subsingleton.elim (α := Fin 1) j i ▸ hj⟩
  | succ k =>
    by_contra! hno
    have := h.le_of_indexLE (indexLE_of_closed_cover S hc hS hno)
    omega

end HeightZeros

end TopComb.Z2

/-! ### Volovikov's theorem -/

namespace TopComb

/-- **Zeros of `𝔖_r`-maps** (Volovikov): for `r` a prime power and a `𝔖_r`-space `X` with
`conn X ≥ (r - 1) D - 1`, every continuous `𝔖_r`-map `X → W_r^{⊕D}` has a zero
(`not_connGE_of_map_Wne`). -/
theorem exists_zero_of_connGE_of_map_W {r D : ℕ} (hr : IsPrimePow r) {X : Type}
    [TopologicalSpace X] [MulAction (Equiv.Perm (Fin r)) X]
    [ContinuousConstSMul (Equiv.Perm (Fin r)) X] (hX : ConnGE X (((r : ℤ) - 1) * D - 1))
    {g : X → Fin r → Fin D → ℝ} (hg : Continuous g) (hgW : ∀ x, g x ∈ W r D)
    (hge : ∀ (π : Equiv.Perm (Fin r)) (x : X), g (π • x) = tupAct π (g x)) : ∃ x, g x = 0 := by
  by_contra! hz
  exact not_connGE_of_map_Wne hr hg (fun x => ⟨hgW x, hz x⟩) hge hX

/-! ### Flag complexes -/

namespace FlagComplex

open PreAbstractSimplicialComplex

variable {ι : Type*} {G : Data ι}

/-- The involution of the realization of a flag complex with an involution on its vertices, such as
a Vietoris–Rips complex of a sphere with the antipodal map, is an involution. -/
theorem action_involutive (h : Refl G) : Function.Involutive (action h) := fun x =>
  Subtype.ext <| by
    simp only [action, SimplicialMap.realizationMap_val]
    rw [← Finsupp.mapDomain_comp]
    have hcomp : (⇑(deck h) ∘ ⇑(deck h) : ι → ι) = id := funext G.ss
    rw [hcomp, Finsupp.mapDomain_id]

theorem continuous_action (h : Refl G) : Continuous (action h) := (action h).continuous

end FlagComplex

/-! ### Box complexes -/

namespace BoxComplex

open Signed

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem involution_involutive : Function.Involutive (involution G) := fun p =>
  Subtype.ext (funext fun i => congrArg p.val ((graph G).ss i))

theorem continuous_involution : Continuous (involution G) := by
  have : Continuous fun p : FlagComplex.points (graph G) => p.val ∘ (graph G).s :=
    continuous_pi fun i => (continuous_apply ((graph G).s i)).comp continuous_subtype_val
  exact continuous_induced_rng.mpr this

/-- The box complex of a graph without vertices is empty. -/
theorem isEmpty_points_of_colorable_zero (h : G.Colorable 0) :
    IsEmpty (FlagComplex.points (graph G)) := by
  have : IsEmpty V := G.colorable_zero_iff.mp h
  refine ⟨fun p => ?_⟩
  have := p.property.1.2
  simp at this

/-- **`χ(G) ≥ coind B₀(G) + 1`**: a coloring with `k` colors gives `ind B₀(G) ≤ k - 1`
(`coloring_index`). -/
theorem succ_le_of_coindexGE {d k : ℕ} (h : CoindexGE (involution G) d) (hc : G.Colorable k) :
    d + 1 ≤ k := by
  rcases k with _ | c
  · have := isEmpty_points_of_colorable_zero G hc
    exact (not_isEmpty_iff.mpr (h.nonempty) this).elim
  · have := h.le_of_indexLE (coloring_index G hc.some)
    omega

theorem coindexGE_succ_le_chromaticNumber {d : ℕ} (h : CoindexGE (involution G) d) :
    ((d + 1 : ℕ) : ℕ∞) ≤ G.chromaticNumber :=
  SimpleGraph.le_chromaticNumber_iff_colorable.mpr fun _ hc => by
    exact_mod_cast succ_le_of_coindexGE G h hc

/-- **`χ(G) ≥ ht B₀(G) + 1`**, for the involution of the box complex as an action of `ℤˣ`
(`Z2.ofInvolution`). -/
theorem succ_le_of_heightGE {V : Type} [Fintype V] (G : SimpleGraph V) {d k : ℕ}
    (h : letI := Z2.ofInvolution (involution G) (involution_involutive G)
      Z2.HeightGE (FlagComplex.points (graph G)) d)
    (hc : G.Colorable k) : d + 1 ≤ k := by
  let := Z2.ofInvolution (involution G) (involution_involutive G)
  rcases k with _ | c
  · have := isEmpty_points_of_colorable_zero G hc
    exact (not_isEmpty_iff.mpr h.nonempty this).elim
  · have := h.le_of_indexLE
      ((Z2.indexLE_ofInvolution_iff (involution_involutive G)).mpr (coloring_index G hc.some))
    omega

theorem heightGE_succ_le_chromaticNumber {V : Type} [Fintype V] (G : SimpleGraph V) {d : ℕ}
    (h : letI := Z2.ofInvolution (involution G) (involution_involutive G)
      Z2.HeightGE (FlagComplex.points (graph G)) d) :
    ((d + 1 : ℕ) : ℕ∞) ≤ G.chromaticNumber :=
  SimpleGraph.le_chromaticNumber_iff_colorable.mpr fun _ hc => by
    exact_mod_cast succ_le_of_heightGE G h hc

end BoxComplex

end TopComb
