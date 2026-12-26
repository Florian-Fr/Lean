module

public import TopComb.CohenMacaulay.Purity
public import TopComb.FaceRing.AcyclicLinks
public import TopComb.FaceRing.CohenMacaulayRing
public import TopComb.LocalHomology.Vanishing

/-!
# Cohen–Macaulay complexes: topological invariance

Let `K` be a simplicial complex of dimension `d` on a finite set of vertices. J. Munkres proved that
`K` is Cohen–Macaulay over `R` if and only if the reduced homology groups `H̃_i(|K|; R)` and all the
local homology groups `H_i(|K|, |K| ∖ {x}; R)` vanish for `i < d`. These conditions do not mention
the triangulation. So the Cohen–Macaulay property depends only on the space `|K|` and on `R`.

For a topological space `X`:

* `TopComb.LocalHomology.IsHomologyAcyclicBelow R X d`: the groups `H̃_i(X; R)` vanish for `i < d`.
* `TopComb.LocalHomology.IsLocallyAcyclicBelow R X d`: the groups `H_i(X, X ∖ {x}; R)` vanish for
  all points `x` and `i < d`.

For a triangulation, that is, a homeomorphism `|K| ≃ X`:

* `TopComb.LocalHomology.isLocallyAcyclicBelow_iff`: the local homology of `X` vanishes below `d` if
  and only if for every face `σ` the reduced homology of `link K σ` vanishes below `d - |σ|`.
* `TopComb.LocalHomology.isCohenMacaulay_iff_of_homeomorph`: **the theorem of Munkres**.
* `TopComb.LocalHomology.isCohenMacaulay_skeleton_iff`: the `m`-skeleton of `K` is Cohen–Macaulay if
  and only if the reduced homology and the local homology of `X` vanish below `m`. So the largest
  dimension of a Cohen–Macaulay skeleton is a topological invariant. Over a field this number is
  known to be the depth of the face ring minus one, which is not proved here.
* `TopComb.LocalHomology.isCohenMacaulay_congr`: two complexes with homeomorphic polyhedra are both
  Cohen–Macaulay or both not Cohen–Macaulay. For example, one can be a subdivision of the other.
* `TopComb.LocalHomology.dimension_eq_of_homeomorph`: the dimension is a topological invariant.
* `TopComb.LocalHomology.ringIsCohenMacaulay_congr`: with Reisner's theorem, for a field `k` the
  Cohen–Macaulay property of the ring `k[K]` depends only on `|K|` and `k`.

## References

* J. Munkres, *Topological results in combinatorics*, Michigan Math. J. 31 (1984), 113–128.
* R. P. Stanley, *Combinatorics and commutative algebra*, second edition, Birkhäuser, 1996.
-/

@[expose] public section

open CategoryTheory Limits TauCeti PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
  TopComb.SetChain

namespace TopComb.LocalHomology

variable (R : Type) [CommRing R]

/-- The reduced singular homology of `X` with coefficients in `R` vanishes in all degrees below `d`.
For `d ≥ 1` the space may be empty. -/
def IsHomologyAcyclicBelow (X : Type) [TopologicalSpace X] (d : ℕ) : Prop :=
  ∀ i < d, IsZero ((reducedSingularHomologyFunctor (ModuleCat.of R R) i).obj (TopCat.of X))

/-- The local homology groups `H_i(X, X ∖ {x}; R)` vanish for all points `x` and all `i < d`. -/
def IsLocallyAcyclicBelow (X : Type) [TopologicalSpace X] (d : ℕ) : Prop :=
  ∀ x : X, ∀ i < d, IsZero (localHomology (ModuleCat.of R R) {x} i)

variable {R} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {d m : ℕ}

theorem IsHomologyAcyclicBelow.of_homeomorph (h : IsHomologyAcyclicBelow R X d) (e : X ≃ₜ Y) :
    IsHomologyAcyclicBelow R Y d := fun i hi =>
  (h i hi).of_iso (e.symm.toHomotopyEquiv.reducedSingularHomologyIso _ i)

theorem IsLocallyAcyclicBelow.of_homeomorph (h : IsLocallyAcyclicBelow R X d) (e : X ≃ₜ Y) :
    IsLocallyAcyclicBelow R Y d := fun y i hi =>
  (h (e.symm y) i hi).of_iso (isoOfHomeomorph _ e.symm y i)

theorem IsLocallyAcyclicBelow.mono (h : IsLocallyAcyclicBelow R X d) (hm : m ≤ d) :
    IsLocallyAcyclicBelow R X m := fun x i hi => h x i (hi.trans_le hm)

theorem IsHomologyAcyclicBelow.mono (h : IsHomologyAcyclicBelow R X d) (hm : m ≤ d) :
    IsHomologyAcyclicBelow R X m := fun i hi => h i (hi.trans_le hm)

/-! ### Vertices in a set of any size -/

/-- Every finite complex is a relabeling of a complex on `Fin n`. -/
theorem exists_relabel {ι : Type*} [Finite ι] (K : PreAbstractSimplicialComplex ι) :
    ∃ (n : ℕ) (f : ι → Fin n), Function.Injective f ∧
      Nonempty (Nerve.Poly K ≃ₜ Nerve.Poly (K.map f)) :=
  ⟨Nat.card ι, Finite.equivFin ι, (Finite.equivFin ι).injective,
    ⟨Nerve.relabelHomeomorph K (Finite.equivFin ι).toEmbedding⟩⟩

/-! ### The local homology and the links -/

section Core

variable {ι : Type} [Finite ι] [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}

theorem isLocallyAcyclicBelow_poly_iff :
    IsLocallyAcyclicBelow R (Nerve.Poly K) d ↔
      ∀ σ ∈ K, IsAcyclicBelow R (link K σ) (d + 1 - σ.card) := by
  have := Fintype.ofFinite ι
  obtain ⟨o⟩ := exists_linearOrder ι
  have hdec : ‹DecidableEq ι› = o.toDecidableEq := Subsingleton.elim _ _
  subst hdec
  constructor
  · intro h σ hσ
    obtain ⟨x, rfl⟩ := exists_support_eq hσ
    have hpos := carrier_card_pos x
    refine isAcyclicBelow_iff.mpr fun j hj => ?_
    have h1 : x.1.1.support.card + j - 1 < d := by omega
    have h2 : x.1.1.support.card + j - 1 + 1 = x.1.1.support.card + j := by omega
    exact (isZero_iff_acyc_link R x h2).mp (h x _ h1)
  · intro h x i hi
    rcases lt_or_ge (i + 1) x.1.1.support.card with h' | h'
    · exact isZero_of_lt _ x h'
    · have h1 : i + 1 - x.1.1.support.card < d + 1 - x.1.1.support.card := by omega
      have h2 : i + 1 = x.1.1.support.card + (i + 1 - x.1.1.support.card) := by omega
      exact (isZero_iff_acyc_link R x h2).mpr (isAcyclicBelow_iff.mp (h _ x.2) _ h1)

omit [DecidableEq ι] in
theorem isHomologyAcyclicBelow_poly_iff (hK : K ≠ ⊥) :
    IsHomologyAcyclicBelow R (Nerve.Poly K) d ↔ IsAcyclicBelow R K (d + 1) := by
  obtain ⟨o⟩ := exists_linearOrder ι
  obtain ⟨σ, hσ⟩ := exists_mem_of_ne_bot hK
  constructor
  · intro h
    refine isAcyclicBelow_iff.mpr fun j hj => ?_
    cases j with
    | zero => exact isAcyclicBelow_iff.mp (isAcyclicBelow_one_of_mem hσ) 0 one_pos
    | succ j => exact (isZero_reducedHomology_iff R K j).mp (h j (by omega))
  · exact fun h i hi => (isZero_reducedHomology_iff R K i).mpr
      (isAcyclicBelow_iff.mp h (i + 1) (by omega))

end Core

section Main

variable {ι κ : Type*} [Finite ι] [Finite κ] [DecidableEq ι] [DecidableEq κ]
  {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ}

/-- **Local homology and links.** Let `X` be triangulated by `K`. The local homology of `X` vanishes
below degree `d` if and only if for every face `σ` of `K` the reduced homology of the link of `σ`
vanishes in the degrees below `d - |σ|`. -/
theorem isLocallyAcyclicBelow_iff (e : Nerve.Poly K ≃ₜ X) :
    IsLocallyAcyclicBelow R X d ↔ ∀ σ ∈ K, IsAcyclicBelow R (link K σ) (d + 1 - σ.card) := by
  obtain ⟨n, f, hf, ⟨e'⟩⟩ := exists_relabel K
  have e₁ := e'.symm.trans e
  rw [show IsLocallyAcyclicBelow R X d ↔ IsLocallyAcyclicBelow R (Nerve.Poly (K.map f)) d from
    ⟨fun h => h.of_homeomorph e₁.symm, fun h => h.of_homeomorph e₁⟩, isLocallyAcyclicBelow_poly_iff]
  constructor
  · intro h σ hσ
    have := h _ (mem_map_iff.mpr ⟨σ, hσ, rfl⟩)
    rwa [← map_link f hf, isAcyclicBelow_map_iff hf, Finset.card_image_of_injective _ hf] at this
  · intro h τ hτ
    obtain ⟨σ, hσ, rfl⟩ := mem_map_iff.mp hτ
    rw [← map_link f hf, isAcyclicBelow_map_iff hf, Finset.card_image_of_injective _ hf]
    exact h σ hσ

omit [DecidableEq ι] in
theorem isHomologyAcyclicBelow_iff (hK : K ≠ ⊥) (e : Nerve.Poly K ≃ₜ X) :
    IsHomologyAcyclicBelow R X d ↔ IsAcyclicBelow R K (d + 1) := by
  obtain ⟨n, f, hf, ⟨e'⟩⟩ := exists_relabel K
  have e₁ := e'.symm.trans e
  have hK' : K.map f ≠ ⊥ := by
    obtain ⟨σ, hσ⟩ := exists_mem_of_ne_bot hK
    intro h
    exact notMem_bot (h ▸ mem_map_iff.mpr ⟨σ, hσ, rfl⟩)
  rw [show IsHomologyAcyclicBelow R X d ↔ IsHomologyAcyclicBelow R (Nerve.Poly (K.map f)) d from
    ⟨fun h => h.of_homeomorph e₁.symm, fun h => h.of_homeomorph e₁⟩,
    isHomologyAcyclicBelow_poly_iff hK', isAcyclicBelow_map_iff hf]

/-- A Cohen–Macaulay complex of dimension `d` is pure. -/
theorem isPure_of_isCohenMacaulay {R ι : Type*} [CommRing R] [Nontrivial R] [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (h : IsCohenMacaulay R K)
    (hd : ∀ σ ∈ K, σ.card ≤ d + 1) (hσ : ∃ σ ∈ K, σ.card = d + 1) : K.IsPure d := by
  obtain ⟨σ, hσK, hc⟩ := hσ
  have := h.isPure (σ := σ) ⟨hσK, fun τ hτ hs =>
    (Finset.eq_of_subset_of_card_le hs (by rw [hc]; exact hd τ hτ)).ge⟩
  rwa [hc, Nat.add_sub_cancel] at this

/-- **Cohen–Macaulay skeleta.** Let `X` be triangulated by a complex `K` of dimension at least `m`.
The `m`-skeleton of `K` is Cohen–Macaulay over `R` if and only if the reduced homology and the local
homology of `X` vanish below degree `m`. -/
theorem isCohenMacaulay_skeleton_iff (hm : ∃ σ ∈ K, σ.card = m + 1) (e : Nerve.Poly K ≃ₜ X) :
    IsCohenMacaulay R (K.skeleton m) ↔
      IsHomologyAcyclicBelow R X m ∧ IsLocallyAcyclicBelow R X m := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact iff_of_true isCohenMacaulay_of_subsingleton
      ⟨fun _ _ => isZero_of_subsingleton R _, fun _ _ _ => isZero_of_subsingleton R _⟩
  obtain ⟨ρ, hρ, hρm⟩ := hm
  have hne : K ≠ ⊥ := fun h => notMem_bot (h ▸ hρ)
  have hlink : ∀ σ ∈ augFaces (K.skeleton m), σ.card ≤ m + 1 →
      (IsAcyclicBelow R (link (K.skeleton m) σ) (m + 1 - σ.card) ↔
        IsAcyclicBelow R (link K σ) (m + 1 - σ.card)) := fun σ hσ hc =>
    isAcyclicBelow_congr fun s hs => by
      rw [mem_link_skeleton_iff, and_iff_left (by omega)]
  have hS : ∀ σ, σ ∈ K.skeleton m ↔ σ ∈ K ∧ σ.card ≤ m + 1 := fun σ => mem_skeleton
  have hSaug : ∀ σ ∈ K, σ.card ≤ m + 1 → σ ∈ augFaces (K.skeleton m) := fun σ h₁ h₂ =>
    .inr ((hS σ).mpr ⟨h₁, h₂⟩)
  rw [isHomologyAcyclicBelow_iff hne e, isLocallyAcyclicBelow_iff e]
  constructor
  · intro h
    have hpure := isPure_of_isCohenMacaulay h (fun σ hσ => ((hS σ).mp hσ).2)
      ⟨ρ, (hS ρ).mpr ⟨hρ, hρm.le⟩, hρm⟩
    have hneS : K.skeleton m ≠ ⊥ := fun h =>
      notMem_bot (h ▸ (hS ρ).mpr ⟨hρ, hρm.le⟩)
    have h' := (isCohenMacaulay_iff_of_isPure hpure hneS).mp h
    constructor
    · have := (hlink ∅ empty_mem_augFaces (by simp)).mp (h' ∅ empty_mem_augFaces)
      rwa [link_empty, Finset.card_empty, Nat.sub_zero] at this
    · intro σ hσ
      rcases le_or_gt σ.card (m + 1) with hc | hc
      · exact (hlink σ (hSaug σ hσ hc) hc).mp (h' σ (hSaug σ hσ hc))
      · rw [Nat.sub_eq_zero_of_le hc.le]
        exact isAcyclicBelow_zero
  · rintro ⟨h₁, h₂⟩
    refine FaceRing.isCohenMacaulay_of_isAcyclicBelow_link (fun σ hσ => ((hS σ).mp hσ).2) ?_
    intro σ hσ
    rcases id hσ with rfl | hσ'
    · refine (hlink ∅ hσ (by simp)).mpr ?_
      rwa [link_empty, Finset.card_empty, Nat.sub_zero]
    · obtain ⟨hσK, hc⟩ := (hS σ).mp hσ'
      exact (hlink σ hσ hc).mpr (h₂ σ hσK)

/-- **The theorem of Munkres** (J. Munkres, *Topological results in combinatorics*, 1984). Let `X`
be triangulated by a complex `K` of dimension `d` on a finite set of vertices. Then `K` is
Cohen–Macaulay over `R` if and only if `H̃_i(X; R) = 0` and `H_i(X, X ∖ {x}; R) = 0` for all points
`x` and all `i < d`. -/
theorem isCohenMacaulay_iff_of_homeomorph (hd : ∀ σ ∈ K, σ.card ≤ d + 1)
    (hσ : ∃ σ ∈ K, σ.card = d + 1) (e : Nerve.Poly K ≃ₜ X) :
    IsCohenMacaulay R K ↔ IsHomologyAcyclicBelow R X d ∧ IsLocallyAcyclicBelow R X d := by
  rw [← isCohenMacaulay_skeleton_iff hσ e, show K.skeleton d = K from
    SetLike.ext fun σ => mem_skeleton.trans (and_iff_left_of_imp (hd σ))]

/-! ### Topological invariance -/

omit [DecidableEq ι] in
/-- The local homology of a triangulated space vanishes above the dimension, and it does not vanish
at some point in the dimension. -/
theorem localHomology_dimension [Nontrivial R] (hd : ∀ σ ∈ K, σ.card ≤ d + 1)
    (hσ : ∃ σ ∈ K, σ.card = d + 1) (e : Nerve.Poly K ≃ₜ X) :
    (∀ x : X, ∀ i, d < i → IsZero (localHomology (ModuleCat.of R R) {x} i)) ∧
      ∃ x : X, ¬ IsZero (localHomology (ModuleCat.of R R) {x} d) := by
  obtain ⟨n, f, hf, ⟨e'⟩⟩ := exists_relabel K
  have e₁ := e'.symm.trans e
  constructor
  · intro x i hi
    refine (isZero_of_card_le R (e₁.symm x) fun τ hτ => ?_).of_iso (isoOfHomeomorph _ e₁.symm x i)
    obtain ⟨σ, hσ, rfl⟩ := mem_map_iff.mp hτ
    rw [Finset.card_image_of_injective _ hf]
    exact (hd σ hσ).trans hi
  · obtain ⟨σ, hσ, hc⟩ := hσ
    obtain ⟨y, hy⟩ := exists_support_eq (mem_map_iff.mpr ⟨σ, hσ, rfl⟩ : σ.image f ∈ K.map f)
    have hcy : y.1.1.support.card = d + 1 := by rw [hy, Finset.card_image_of_injective _ hf, hc]
    refine ⟨e₁ y, fun h => ?_⟩
    have h' := h.of_iso (isoOfHomeomorph (ModuleCat.of R R) e₁ y d)
    rw [isZero_iff_acyc_link R y (j := 0) hcy.symm, acyc_zero_iff] at h'
    obtain ⟨τ, hτ⟩ := exists_mem_of_ne_bot h'
    have hpos := ((link _ _).isRelLowerSet_faces hτ).1.card_pos
    obtain ⟨-, hdis, hτ⟩ := mem_link.mp hτ
    obtain ⟨μ, hμ, hμ'⟩ := mem_map_iff.mp hτ
    have h₁ := hd μ hμ
    have h₂ := congrArg Finset.card hμ'
    rw [Finset.card_image_of_injective _ hf, Finset.card_union_of_disjoint hdis, hcy] at h₂
    omega

omit [DecidableEq ι] [DecidableEq κ] in
/-- **Invariance of the dimension.** Finite complexes with homeomorphic polyhedra have the same
dimension. -/
theorem dimension_eq_of_homeomorph {d' : ℕ} (hd : ∀ σ ∈ K, σ.card ≤ d + 1)
    (hσ : ∃ σ ∈ K, σ.card = d + 1) (hd' : ∀ σ ∈ L, σ.card ≤ d' + 1)
    (hσ' : ∃ σ ∈ L, σ.card = d' + 1) (e : Nerve.Poly K ≃ₜ Nerve.Poly L) : d = d' := by
  obtain ⟨n, f, hf, ⟨e'⟩⟩ := exists_relabel L
  obtain ⟨h₁, x, hx⟩ := localHomology_dimension (R := ℤ) hd hσ (e.trans e')
  obtain ⟨h₂, y, hy⟩ := localHomology_dimension (R := ℤ) hd' hσ' e'
  refine le_antisymm (not_lt.mp fun h => hx (h₂ x d h)) (not_lt.mp fun h => hy (h₁ y d' h))

omit [DecidableEq ι] in
theorem nonempty_poly_iff : Nonempty (Nerve.Poly K) ↔ K ≠ ⊥ := by
  classical
  have := Fintype.ofFinite ι
  constructor
  · rintro ⟨x⟩ h
    exact notMem_bot ((SetLike.ext_iff.mp h x.1.1.support).mp x.2)
  · intro h
    obtain ⟨σ, hσ⟩ := exists_mem_of_ne_bot h
    exact ⟨(exists_support_eq hσ).choose⟩

/-- **The Cohen–Macaulay property is a topological invariant** (J. Munkres, 1984). If the polyhedra
of two finite complexes are homeomorphic, for example if one complex is a subdivision of the other,
then one is Cohen–Macaulay over `R` if and only if the other is. -/
theorem isCohenMacaulay_congr (e : Nerve.Poly K ≃ₜ Nerve.Poly L) :
    IsCohenMacaulay R K ↔ IsCohenMacaulay R L := by
  by_cases hK : K = ⊥
  · have hL : L = ⊥ := by
      by_contra hL
      exact nonempty_poly_iff.mp ((nonempty_poly_iff.mpr hL).map e.symm) hK
    subst hK hL
    exact iff_of_true isCohenMacaulay_bot isCohenMacaulay_bot
  have hL : L ≠ ⊥ := nonempty_poly_iff.mp ((nonempty_poly_iff.mpr hK).map e)
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  obtain ⟨d, hd, hσ⟩ := (FaceRing.eq_bot_or_exists_card_eq K).resolve_left hK
  obtain ⟨d', hd', hσ'⟩ := (FaceRing.eq_bot_or_exists_card_eq L).resolve_left hL
  obtain rfl := dimension_eq_of_homeomorph hd hσ hd' hσ' e
  obtain ⟨n, f, hf, ⟨e'⟩⟩ := exists_relabel L
  rw [isCohenMacaulay_iff_of_homeomorph hd hσ (e.trans e'),
    isCohenMacaulay_iff_of_homeomorph hd' hσ' e']

/-- **The Cohen–Macaulay property of the face ring is a topological invariant.** Let `k` be a field.
If the polyhedra of two finite complexes are homeomorphic, the face ring of one is a Cohen–Macaulay
ring if and only if the face ring of the other is. -/
theorem ringIsCohenMacaulay_congr {k : Type} [Field k] (e : Nerve.Poly K ≃ₜ Nerve.Poly L) :
    Ring.IsCohenMacaulay (K.StanleyReisnerRing k) ↔
      Ring.IsCohenMacaulay (L.StanleyReisnerRing k) := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  rw [FaceRing.ringIsCohenMacaulay_stanleyReisnerRing_iff,
    FaceRing.ringIsCohenMacaulay_stanleyReisnerRing_iff, isCohenMacaulay_congr e]

end Main

end TopComb.LocalHomology
