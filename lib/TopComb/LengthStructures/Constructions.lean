module

public import TopComb.LengthStructures.Basic

/-!
# Constructions of length structures

* `LengthStructure.comap`: the length structure induced by a map `f : X → Y`. A path in `X` is
  admissible if its composition with `f` is admissible in `Y`, and its length is the length of the
  composition.
* `IsPathClass`: classes of paths that are closed under restriction, concatenation and affine
  changes of the parameter. `LengthStructure.restrict` admits only the paths of such a class, and
  `LengthStructure.penalize` gives the paths outside the class the length `∞`. Both give the same
  distance (`LengthStructure.pathEDist_penalize`).
* `Piecewise`: the paths that are finite concatenations of paths with a given property.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 2.2.
-/

@[expose] public section

open Set Filter TauCeti
open scoped Topology ENNReal NNReal

namespace TopComb.LengthStructures

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {γ δ : ℝ → X} {a b c : ℝ}
  {x y : X}

/-! ### Comparison of length structures -/

namespace LengthStructure

/-- If the admissible paths of `L'` are admissible for `L` and not longer for `L` than for `L'`,
then the distance of `L` is at most the distance of `L'`. -/
theorem pathEDist_mono {L L' : LengthStructure X}
    (h : ∀ γ a b, L'.Adm γ a b → L.Adm γ a b ∧ L.len γ a b ≤ L'.len γ a b) (x y : X) :
    L.pathEDist x y ≤ L'.pathEDist x y := by
  refine le_pathEDist_iff.2 fun γ a b hγ hx hy => ?_
  rw [← hx, ← hy]
  exact (pathEDist_le_len (h γ a b hγ).1).trans (h γ a b hγ).2

/-- Compatibility with the topology is inherited by length structures with fewer admissible paths
and larger lengths. -/
theorem IsCompatible.mono {L L' : LengthStructure X} (hL : L.IsCompatible)
    (h : ∀ γ a b, L'.Adm γ a b → L.Adm γ a b ∧ L.len γ a b ≤ L'.len γ a b) : L'.IsCompatible := by
  intro x U hU
  obtain ⟨ε, hε, h'⟩ := hL x U hU
  exact ⟨ε, hε, fun γ a b hγ hx hb => (h' γ a b (h γ a b hγ).1 hx hb).trans (h γ a b hγ).2⟩

/-! ### The induced length structure -/

/-- **The induced length structure** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Example 2.2.3). Let `f : X → Y` be a map to a space with a length structure. A
continuous path in `X` is admissible if its composition with `f` is admissible, and its length is
the length of the composition. -/
def comap (f : X → Y) (L : LengthStructure Y) : LengthStructure X where
  Adm γ a b := ContinuousOn γ (Icc a b) ∧ L.Adm (f ∘ γ) a b
  len γ a b := L.len (f ∘ γ) a b
  le_of_adm h := L.le_of_adm h.2
  continuousOn_of_adm h := h.1
  adm_congr h e := ⟨h.1.congr e.symm, L.adm_congr h.2 (e.comp_left)⟩
  len_congr h e := L.len_congr h.2 e.comp_left
  adm_const x _ _ h := ⟨continuousOn_const, L.adm_const (f x) h⟩
  len_const x _ _ h := L.len_const (f x) h
  adm_mono h hac hcd hdb := ⟨h.1.mono (Icc_subset_Icc hac hdb), L.adm_mono h.2 hac hcd hdb⟩
  adm_trans {γ a b c} h h' := ⟨by
    rw [← Icc_union_Icc_eq_Icc (L.le_of_adm h.2) (L.le_of_adm h'.2)]
    exact h.1.union_of_isClosed h'.1 isClosed_Icc isClosed_Icc, L.adm_trans h.2 h'.2⟩
  adm_comp_affine {γ α β c d} hα h := ⟨h.1.comp (by fun_prop) fun t ht =>
    ⟨by have := mul_le_mul_of_nonneg_left ht.1 hα.le; gcongr,
      by have := mul_le_mul_of_nonneg_left ht.2 hα.le; gcongr⟩, L.adm_comp_affine hα h.2⟩
  adm_comp_neg h := ⟨h.1.comp (by fun_prop) fun t ht => ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩,
    L.adm_comp_neg h.2⟩
  len_add_len h := L.len_add_len h.2
  continuousOn_len h := L.continuousOn_len h.2
  len_comp_affine hα h := L.len_comp_affine hα h.2
  len_comp_neg h := L.len_comp_neg h.2

variable {f : X → Y} {L : LengthStructure Y}

theorem comap_adm_iff :
    (L.comap f).Adm γ a b ↔ ContinuousOn γ (Icc a b) ∧ L.Adm (f ∘ γ) a b := Iff.rfl

@[simp]
theorem comap_len : (L.comap f).len γ a b = L.len (f ∘ γ) a b := rfl

/-- The map `f` does not increase the distances of the induced length structure. -/
theorem pathEDist_le_pathEDist_comap (x y : X) :
    L.pathEDist (f x) (f y) ≤ (L.comap f).pathEDist x y := by
  refine le_pathEDist_iff.2 fun γ a b hγ hx hy => ?_
  have h : L.pathEDist ((f ∘ γ) a) ((f ∘ γ) b) ≤ L.len (f ∘ γ) a b :=
    pathEDist_le_len (comap_adm_iff.1 hγ).2
  rwa [Function.comp_apply, Function.comp_apply, hx, hy] at h

/-- If `X` has the topology induced by `f`, then the length structure induced by a compatible length
structure is compatible. -/
theorem IsCompatible.comap (hL : L.IsCompatible) (hf : Topology.IsInducing f) :
    (L.comap f).IsCompatible := by
  intro x U hU
  obtain ⟨V, hV, hVU⟩ := (hf.nhds_eq_comap x ▸ hU : U ∈ Filter.comap f (𝓝 (f x)))
  obtain ⟨ε, hε, h⟩ := hL (f x) V hV
  exact ⟨ε, hε, fun γ a b hγ hx hb => h (f ∘ γ) a b hγ.2 (congrArg f hx) fun hV => hb (hVU hV)⟩

/-- In a totally disconnected space the paths are constant, so that a point is accessible only from
itself. -/
theorem accessible_iff_eq [TotallyDisconnectedSpace X] {L : LengthStructure X} :
    L.Accessible x y ↔ x = y := by
  refine ⟨?_, fun h => h ▸ (equivalence_accessible L).refl x⟩
  rintro ⟨γ, a, b, hγ, rfl, rfl, -⟩
  have hab := L.le_of_adm hγ
  exact (isPreconnected_Icc.image γ (L.continuousOn_of_adm hγ)).subsingleton
    (mem_image_of_mem γ (left_mem_Icc.2 hab)) (mem_image_of_mem γ (right_mem_Icc.2 hab))

end LengthStructure

/-- The length structure induced by the inclusion of a subset `A` of a metric space from the length
of curves gives the intrinsic distance of `A`. -/
theorem pathEDist_comap_ofMetric {X : Type*} [PseudoEMetricSpace X] {A : Set X} (x y : A) :
    ((ofMetric X).comap ((↑) : A → X)).pathEDist x y = intrinsicEDist x y := by
  rw [← pathEDist_ofMetric]
  refine le_antisymm (LengthStructure.pathEDist_mono (fun γ a b h => ?_) x y)
    (LengthStructure.pathEDist_mono (fun γ a b h => ?_) x y)
  · rw [ofMetric_adm_iff] at h
    exact ⟨⟨h.2, ofMetric_adm_iff.2
      ⟨h.1, continuous_subtype_val.comp_continuousOn h.2⟩⟩, le_rfl⟩
  · exact ⟨ofMetric_adm_iff.2 ⟨LengthStructure.le_of_adm _ h.2, h.1⟩, le_rfl⟩

/-! ### Classes of paths -/

/-- A **class of paths**: a property of paths on intervals that contains the constant paths and is
closed under restriction, concatenation and affine changes of the parameter. -/
structure IsPathClass {X : Type*} (P : (ℝ → X) → ℝ → ℝ → Prop) : Prop where
  /-- The property depends only on the values on the interval. -/
  congr {γ δ : ℝ → X} {a b : ℝ} : P γ a b → EqOn γ δ (Icc a b) → P δ a b
  /-- Constant paths belong to the class. -/
  const (x : X) {a b : ℝ} : a ≤ b → P (fun _ => x) a b
  /-- The class is closed under restriction. -/
  mono {γ : ℝ → X} {a b c d : ℝ} : P γ a b → a ≤ c → c ≤ d → d ≤ b → P γ c d
  /-- The class is closed under concatenation. -/
  trans {γ : ℝ → X} {a b c : ℝ} : P γ a b → P γ b c → P γ a c
  /-- The class is closed under increasing affine changes of the parameter. -/
  comp_affine {γ : ℝ → X} {α β c d : ℝ} : 0 < α → P γ (α * c + β) (α * d + β) →
    P (fun t => γ (α * t + β)) c d
  /-- The class is closed under the change of direction. -/
  comp_neg {γ : ℝ → X} {c d : ℝ} : P γ (-d) (-c) → P (fun t => γ (-t)) c d

namespace LengthStructure

variable {L : LengthStructure X} {P : (ℝ → X) → ℝ → ℝ → Prop}

/-- **Restriction of the class of admissible paths**: the length is the given one, and only the
paths of the class `P` are admissible. -/
def restrict (L : LengthStructure X) (P : (ℝ → X) → ℝ → ℝ → Prop) (hP : IsPathClass P) :
    LengthStructure X where
  Adm γ a b := L.Adm γ a b ∧ P γ a b
  len := L.len
  le_of_adm h := L.le_of_adm h.1
  continuousOn_of_adm h := L.continuousOn_of_adm h.1
  adm_congr h e := ⟨L.adm_congr h.1 e, hP.congr h.2 e⟩
  len_congr h e := L.len_congr h.1 e
  adm_const x _ _ h := ⟨L.adm_const x h, hP.const x h⟩
  len_const x _ _ h := L.len_const x h
  adm_mono h hac hcd hdb := ⟨L.adm_mono h.1 hac hcd hdb, hP.mono h.2 hac hcd hdb⟩
  adm_trans h h' := ⟨L.adm_trans h.1 h'.1, hP.trans h.2 h'.2⟩
  adm_comp_affine hα h := ⟨L.adm_comp_affine hα h.1, hP.comp_affine hα h.2⟩
  adm_comp_neg h := ⟨L.adm_comp_neg h.1, hP.comp_neg h.2⟩
  len_add_len h := L.len_add_len h.1
  continuousOn_len h := L.continuousOn_len h.1
  len_comp_affine hα h := L.len_comp_affine hα h.1
  len_comp_neg h := L.len_comp_neg h.1

theorem restrict_adm_iff {hP : IsPathClass P} :
    (L.restrict P hP).Adm γ a b ↔ L.Adm γ a b ∧ P γ a b := Iff.rfl

@[simp]
theorem restrict_len {hP : IsPathClass P} : (L.restrict P hP).len = L.len := rfl

theorem pathEDist_le_restrict {hP : IsPathClass P} (x y : X) :
    L.pathEDist x y ≤ (L.restrict P hP).pathEDist x y :=
  pathEDist_mono (L := L) (L' := L.restrict P hP) (fun _ _ _ h => ⟨h.1, le_rfl⟩) x y

theorem IsCompatible.restrict (hL : L.IsCompatible) (hP : IsPathClass P) :
    (L.restrict P hP).IsCompatible :=
  hL.mono (L' := L.restrict P hP) fun _ _ _ h => ⟨h.1, le_rfl⟩

open scoped Classical in
/-- **Infinite length outside a class of paths**: the admissible paths are the given ones, and the
length is the given one for the paths of the class `P` and `∞` for all other paths. -/
noncomputable def penalize (L : LengthStructure X) (P : (ℝ → X) → ℝ → ℝ → Prop)
    (hP : IsPathClass P) : LengthStructure X where
  Adm := L.Adm
  len γ a b := if P γ a b then L.len γ a b else ∞
  le_of_adm := L.le_of_adm
  continuousOn_of_adm := L.continuousOn_of_adm
  adm_congr := L.adm_congr
  len_congr h e := by
    rw [L.len_congr h e, if_congr ⟨fun h => hP.congr h e, fun h => hP.congr h e.symm⟩ rfl rfl]
  adm_const := L.adm_const
  len_const x _ _ h := by rw [ite_eq_left (hP.const x h), L.len_const x h]
  adm_mono := L.adm_mono
  adm_trans := L.adm_trans
  adm_comp_affine := L.adm_comp_affine
  adm_comp_neg := L.adm_comp_neg
  len_add_len {γ a b c} h hab hbc := by
    by_cases h1 : P γ a c
    · rw [ite_eq_left h1, ite_eq_left (hP.mono h1 le_rfl hab hbc),
        ite_eq_left (hP.mono h1 hab hbc le_rfl), L.len_add_len h hab hbc]
    · rw [ite_eq_right h1]
      by_cases h2 : P γ a b
      · rw [ite_eq_right (fun h3 => h1 (hP.trans h2 h3)), add_top]
      · rw [ite_eq_right h2, top_add]
  continuousOn_len {γ a b} h hfin := by
    have h1 : P γ a b := by
      by_contra h1
      exact hfin (ite_eq_right h1)
    rw [ite_eq_left h1] at hfin
    exact (L.continuousOn_len h hfin).congr fun t ht =>
      ite_eq_left (hP.mono h1 le_rfl ht.1 ht.2)
  len_comp_affine {γ α β c d} hα h := by
    rw [L.len_comp_affine hα h]
    refine if_congr ⟨fun h1 => ?_, hP.comp_affine hα⟩ rfl rfl
    have h2 := hP.comp_affine (γ := fun t => γ (α * t + β)) (α := α⁻¹) (β := -(α⁻¹ * β))
      (c := α * c + β) (d := α * d + β) (inv_pos.2 hα) (by
        have e (t : ℝ) : α⁻¹ * (α * t + β) + -(α⁻¹ * β) = t := by field_simp; ring
        rwa [e, e])
    refine hP.congr h2 fun t _ => congrArg γ ?_
    field_simp
    ring
  len_comp_neg {γ c d} h := by
    rw [L.len_comp_neg h]
    refine if_congr ⟨fun h1 => ?_, hP.comp_neg⟩ rfl rfl
    have h2 := hP.comp_neg (γ := fun t => γ (-t)) (c := -d) (d := -c) (by rwa [neg_neg, neg_neg])
    simpa only [neg_neg] using h2

@[simp]
theorem penalize_adm {hP : IsPathClass P} : (L.penalize P hP).Adm = L.Adm := rfl

theorem penalize_len_of_mem {hP : IsPathClass P} (h : P γ a b) :
    (L.penalize P hP).len γ a b = L.len γ a b := by
  classical exact ite_eq_left h

theorem penalize_len_of_not_mem {hP : IsPathClass P} (h : ¬P γ a b) :
    (L.penalize P hP).len γ a b = ∞ := by
  classical exact ite_eq_right h

/-- Paths of infinite length do not contribute to the distance: admitting only the paths of a class
and giving the other paths infinite length lead to the same distance. -/
theorem pathEDist_penalize {hP : IsPathClass P} (x y : X) :
    (L.penalize P hP).pathEDist x y = (L.restrict P hP).pathEDist x y := by
  refine le_antisymm (pathEDist_mono (L := L.penalize P hP) (L' := L.restrict P hP) (fun γ a b h =>
    ⟨h.1, (penalize_len_of_mem h.2).le⟩) x y) (le_pathEDist_iff.2 fun γ a b hγ hx hy => ?_)
  by_cases h : P γ a b
  · rw [penalize_len_of_mem h, ← hx, ← hy]
    exact pathEDist_le_len (L := L.restrict P hP) ⟨hγ, h⟩
  · rw [penalize_len_of_not_mem h]
    exact le_top

theorem IsCompatible.penalize (hL : L.IsCompatible) (hP : IsPathClass P) :
    (L.penalize P hP).IsCompatible := by
  refine hL.mono fun γ a b h => ⟨h, ?_⟩
  by_cases h1 : P γ a b
  · exact (penalize_len_of_mem h1).ge
  · rw [penalize_len_of_not_mem h1]
    exact le_top

end LengthStructure

/-! ### Piecewise defined classes -/

/-- The path `γ` on `[a, b]` is a finite concatenation of paths with the property `Q`. -/
inductive Piecewise {X : Type*} (Q : (ℝ → X) → ℝ → ℝ → Prop) (γ : ℝ → X) : ℝ → ℝ → Prop
  /-- A path with the property `Q`. -/
  | of {a b : ℝ} : a ≤ b → Q γ a b → Piecewise Q γ a b
  /-- A concatenation. -/
  | trans {a b c : ℝ} : Piecewise Q γ a b → Piecewise Q γ b c → Piecewise Q γ a c

namespace Piecewise

variable {X : Type*} {γ : ℝ → X} {Q : (ℝ → X) → ℝ → ℝ → Prop}

theorem le (h : Piecewise Q γ a b) : a ≤ b := by
  induction h with
  | of h => exact h
  | trans _ _ h1 h2 => exact h1.trans h2

theorem continuousOn [TopologicalSpace X] (hQ : ∀ γ a b, Q γ a b → ContinuousOn γ (Icc a b))
    (h : Piecewise Q γ a b) : ContinuousOn γ (Icc a b) := by
  induction h with
  | of _ h => exact hQ _ _ _ h
  | trans h h' h1 h2 =>
    rw [← Icc_union_Icc_eq_Icc h.le h'.le]
    exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc

/-- The finite concatenations of paths with a property `Q` are a class of paths, if `Q` holds for
constant paths and is closed under restriction and affine changes of the parameter. -/
theorem isPathClass
    (hcongr : ∀ γ δ a b, Q γ a b → EqOn γ δ (Icc a b) → Q δ a b)
    (hconst : ∀ x a b, a ≤ b → Q (fun _ => x) a b)
    (hmono : ∀ γ a b c d, Q γ a b → a ≤ c → c ≤ d → d ≤ b → Q γ c d)
    (haffine : ∀ γ α β c d, 0 < α → Q γ (α * c + β) (α * d + β) → Q (fun t => γ (α * t + β)) c d)
    (hneg : ∀ γ c d, Q γ (-d) (-c) → Q (fun t => γ (-t)) c d) :
    IsPathClass (Piecewise Q) where
  congr {γ δ a b} h e := by
    induction h with
    | of h h' => exact .of h (hcongr _ _ _ _ h' e)
    | trans h h' ih ih' =>
      exact .trans (ih (e.mono (Icc_subset_Icc le_rfl h'.le)))
        (ih' (e.mono (Icc_subset_Icc h.le le_rfl)))
  const x _ _ h := .of h (hconst x _ _ h)
  mono {γ a b c d} h := by
    induction h generalizing c d with
    | of h h' => exact fun h1 h2 h3 => .of h2 (hmono _ _ _ _ _ h' h1 h2 h3)
    | @trans a e b h h' ih ih' =>
      intro h1 h2 h3
      rcases le_total d e with hde | hed
      · exact ih h1 h2 hde
      rcases le_total c e with hce | hec
      · exact .trans (ih h1 hce le_rfl) (ih' le_rfl hed h3)
      · exact ih' hec h2 h3
  trans := .trans
  comp_affine {γ α β c d} hα h := by
    have key (p q : ℝ) (h : Piecewise Q γ p q) :
        Piecewise Q (fun t => γ (α * t + β)) ((p - β) / α) ((q - β) / α) := by
      have e (r : ℝ) : α * ((r - β) / α) + β = r := by field_simp; ring
      induction h with
      | of h h' =>
        exact .of (by gcongr) (haffine _ _ _ _ _ hα (by rwa [e, e]))
      | trans _ _ ih ih' => exact ih.trans ih'
    have e (r : ℝ) : (α * r + β - β) / α = r := by field_simp; ring
    have := key _ _ h
    rwa [e, e] at this
  comp_neg {γ c d} h := by
    have key (p q : ℝ) (h : Piecewise Q γ p q) : Piecewise Q (fun t => γ (-t)) (-q) (-p) := by
      induction h with
      | of h h' => exact .of (neg_le_neg h) (hneg _ _ _ (by rwa [neg_neg, neg_neg]))
      | trans _ _ ih ih' => exact ih'.trans ih
    simpa only [neg_neg] using key _ _ h

end Piecewise

end TopComb.LengthStructures
