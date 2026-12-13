module

public import TopComb.Combinatorics.Pseudomanifold.Basic
public import PaperLib.AlgebraicTopology.SimplicialComplex.Sperner

/-!
# Carried subdivisions, Sperner colorings and rainbow facets

A simplicial complex `L` (on vertices `ι`) subdivides a complex `B` (on vertices `β`) through a
*carrier map* `κ : ι → Finset β` that sends each vertex of `L` to the face of `B` it subdivides.
For a face `τ` of `B`, `carriedSub L κ τ` is the subcomplex of faces of `L` all of whose vertices
are carried by faces of `τ`. `IsCarriedSubdivision L B κ` asks that each of these pieces is a weak
`(dim τ)`-pseudomanifold whose boundary consists of the pieces over the facets of `τ`, that every
vertex of `B` is subdivided by an odd number of vertices, and that every face of `L` is carried by
a face of `B`. Geometric triangulations of the boundary of a polytope satisfy this, and it is
what the Sperner-type arguments of arXiv:1701.04955, §4, use.

* `IsCarriedSubdivision.odd_ncard_rainbow`: Sperner's lemma for every piece: a Sperner coloring
  colors an odd number of facets of `carriedSub L κ τ` with all colors of `τ`.
* `exists_rainbowFacet_superset`: Lemma 4.6 of arXiv:1701.04955. If `∂K` is a carried subdivision
  of `B` and `c` is a Sperner coloring, every facet `σ` of `B` is exhibited by a rainbow facet of
  `K`: a facet whose `d + 1` colors are distinct and contain the `d` colors of `σ`. The proof
  merges the colors outside `σ` into one and applies the door-counting parity of PaperLib to `K`.
* `IsCarriedSubdivision.isWeakPseudomanifold_carriedSub_restrictTo`: gluing. If the faces of `B`
  inside a vertex set `X` form a weak pseudomanifold, so do the faces of `L` carried inside `X`,
  and its boundary ridges are those carried by boundary ridges.
-/

@[expose] public section

open PreAbstractSimplicialComplex

namespace TopComb.Pseudomanifold

variable {ι β : Type*}

/-- The subcomplex of `L` of the faces whose vertices are all carried by subsets of `τ`. -/
def carriedSub (L : PreAbstractSimplicialComplex ι) (κ : ι → Finset β) (τ : Finset β) :
    PreAbstractSimplicialComplex ι where
  faces := {ρ | ρ ∈ L ∧ ∀ x ∈ ρ, κ x ⊆ τ}
  isRelLowerSet_faces := by
    rintro a ⟨haL, ha⟩
    exact ⟨(L.isRelLowerSet_faces haL).1, fun {b} hba hb =>
      ⟨(L.isRelLowerSet_faces haL).2 hba hb, fun x hx => ha x (hba hx)⟩⟩

theorem mem_carriedSub {L : PreAbstractSimplicialComplex ι} {κ : ι → Finset β} {τ : Finset β}
    {ρ : Finset ι} : ρ ∈ carriedSub L κ τ ↔ ρ ∈ L ∧ ∀ x ∈ ρ, κ x ⊆ τ := Iff.rfl

theorem carriedSub_mono {L : PreAbstractSimplicialComplex ι} {κ : ι → Finset β} {τ τ' : Finset β}
    (h : τ ⊆ τ') : carriedSub L κ τ ≤ carriedSub L κ τ' :=
  fun _ hρ => ⟨hρ.1, fun x hx => (hρ.2 x hx).trans h⟩

theorem carriedSub_le (L : PreAbstractSimplicialComplex ι) (κ : ι → Finset β) (τ : Finset β) :
    carriedSub L κ τ ≤ L := fun _ hρ => hρ.1

/-- The faces of `B` contained in a vertex set `X`. -/
def restrictTo (B : PreAbstractSimplicialComplex β) (X : Finset β) :
    PreAbstractSimplicialComplex β where
  faces := {μ | μ ∈ B ∧ μ ⊆ X}
  isRelLowerSet_faces := by
    rintro a ⟨haB, ha⟩
    exact ⟨(B.isRelLowerSet_faces haB).1, fun {b} hba hb =>
      ⟨(B.isRelLowerSet_faces haB).2 hba hb, hba.trans ha⟩⟩

theorem mem_restrictTo {B : PreAbstractSimplicialComplex β} {X μ : Finset β} :
    μ ∈ restrictTo B X ↔ μ ∈ B ∧ μ ⊆ X := Iff.rfl

/-- `L` is a subdivision of `B` with carrier map `κ` (the vertex `x` of `L` subdivides the face
`κ x` of `B`): `L` is finite; vertices are carried by faces of `B`; every face of `L` is carried by
a face of `B`; for every face `τ` of `B` the faces carried by `τ` form a weak
`(dim τ)`-pseudomanifold whose boundary is the union of the faces carried by the facets of `τ`;
and every vertex of `B` is subdivided by an odd number of vertices of `L`. -/
structure IsCarriedSubdivision [DecidableEq β] (L : PreAbstractSimplicialComplex ι)
    (B : PreAbstractSimplicialComplex β) (κ : ι → Finset β) : Prop where
  finite : L.faces.Finite
  carrier_mem : ∀ x, ({x} : Finset ι) ∈ L → κ x ∈ B
  exists_carrier : ∀ ρ ∈ L, ∃ τ ∈ B, ∀ x ∈ ρ, κ x ⊆ τ
  isWeakPseudomanifold : ∀ τ ∈ B, (carriedSub L κ τ).IsWeakPseudomanifold (τ.card - 1)
  mem_boundary_iff : ∀ τ ∈ B, 2 ≤ τ.card → ∀ ρ,
    ρ ∈ (carriedSub L κ τ).pseudomanifoldBoundary (τ.card - 1) ↔
      ∃ b ∈ τ, ρ ∈ carriedSub L κ (τ.erase b)
  odd_vertices : ∀ b, ({b} : Finset β) ∈ B →
    Odd (Set.ncard {x | ({x} : Finset ι) ∈ carriedSub L κ {b}})

/-- A coloring `c` of the vertices is a Sperner coloring with respect to `B` (for the carrier map
`κ` of the subdivision `L` of `B`) if every vertex of `L` gets a color among the vertices of the
face of `B` it subdivides. -/
def IsSpernerColoringWrt (L : PreAbstractSimplicialComplex ι) (κ : ι → Finset β) (c : ι → β) :
    Prop :=
  ∀ x, ({x} : Finset ι) ∈ L → c x ∈ κ x

/-- A rainbow facet of a `d`-dimensional complex: a facet whose `d + 1` vertices have pairwise
distinct colors. -/
def IsRainbowFacet [DecidableEq β] (K : PreAbstractSimplicialComplex ι) (d : ℕ) (c : ι → β)
    (F : Finset ι) : Prop :=
  F ∈ K ∧ F.card = d + 1 ∧ (F.image c).card = d + 1

/-- The sets of colors of the rainbow facets. -/
def rainbowColorSets [DecidableEq β] (K : PreAbstractSimplicialComplex ι) (d : ℕ) (c : ι → β) :
    Set (Finset β) :=
  {S | ∃ F, IsRainbowFacet K d c F ∧ F.image c = S}

theorem finite_rainbowColorSets [DecidableEq β] {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.faces.Finite) (c : ι → β) : (rainbowColorSets K d c).Finite := by
  refine (hK.image (fun F => F.image c)).subset ?_
  rintro S ⟨F, hF, rfl⟩
  exact ⟨F, hF.1, rfl⟩

section Facts

variable {L : PreAbstractSimplicialComplex ι} {B : PreAbstractSimplicialComplex β}
  {κ : ι → Finset β}

theorem singleton_mem_of_mem {L : PreAbstractSimplicialComplex ι} {ρ : Finset ι} (hρ : ρ ∈ L)
    {x : ι} (hx : x ∈ ρ) : ({x} : Finset ι) ∈ L :=
  (L.isRelLowerSet_faces hρ).2 (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x)

theorem mem_of_mem_of_subset {L : PreAbstractSimplicialComplex ι} {ρ σ : Finset ι} (hσ : σ ∈ L)
    (h : ρ ⊆ σ) (hρ : ρ.Nonempty) : ρ ∈ L :=
  (L.isRelLowerSet_faces hσ).2 h hρ

theorem nonempty_of_mem {L : PreAbstractSimplicialComplex ι} {ρ : Finset ι} (hρ : ρ ∈ L) :
    ρ.Nonempty :=
  (L.isRelLowerSet_faces hρ).1

/-- A face of cardinality `d` of the boundary `∂_d K` is a boundary ridge. -/
theorem isBoundaryRidge_of_mem_pseudomanifoldBoundary {K : PreAbstractSimplicialComplex ι}
    {d : ℕ} {ρ : Finset ι} (hρ : ρ ∈ K.pseudomanifoldBoundary d) (hcard : ρ.card = d) :
    K.IsBoundaryRidge d ρ := by
  obtain ⟨-, ρ', hρ', hsub⟩ := mem_pseudomanifoldBoundary_iff.mp hρ
  have : ρ = ρ' := Finset.eq_of_subset_of_card_le hsub
    (by rw [(isRidge_iff.mp (isBoundaryRidge_iff.mp hρ').1).2, hcard])
  exact this ▸ hρ'

theorem mem_pseudomanifoldBoundary_of_isBoundaryRidge {K : PreAbstractSimplicialComplex ι}
    {d : ℕ} {ρ : Finset ι} (hρ : K.IsBoundaryRidge d ρ) : ρ ∈ K.pseudomanifoldBoundary d :=
  mem_pseudomanifoldBoundary_iff.mpr
    ⟨nonempty_of_mem (isRidge_iff.mp (isBoundaryRidge_iff.mp hρ).1).1, ρ, hρ, Finset.Subset.rfl⟩

variable [DecidableEq β]

theorem IsCarriedSubdivision.card_le (hL : IsCarriedSubdivision L B κ) {τ : Finset β}
    (hτ : τ ∈ B) {ρ : Finset ι} (hρ : ρ ∈ carriedSub L κ τ) : ρ.card ≤ τ.card := by
  have h := (hL.isWeakPseudomanifold τ hτ).isPure.card_le hρ
  have := Finset.card_pos.mpr (nonempty_of_mem hτ)
  omega

theorem mem_carriedSub_iff_biUnion {ρ : Finset ι} {τ : Finset β} :
    ρ ∈ carriedSub L κ τ ↔ ρ ∈ L ∧ ρ.biUnion κ ⊆ τ := by
  rw [mem_carriedSub, Finset.biUnion_subset]

theorem IsCarriedSubdivision.biUnion_mem (hL : IsCarriedSubdivision L B κ) {ρ : Finset ι}
    (hρ : ρ ∈ L) : ρ.biUnion κ ∈ B := by
  obtain ⟨τ, hτ, hsub⟩ := hL.exists_carrier ρ hρ
  obtain ⟨x, hx⟩ := nonempty_of_mem hρ
  have hne : (κ x).Nonempty := nonempty_of_mem (hL.carrier_mem x (singleton_mem_of_mem hρ hx))
  exact mem_of_mem_of_subset hτ (Finset.biUnion_subset.mpr hsub)
    (hne.mono (Finset.subset_biUnion_of_mem κ hx))

theorem IsCarriedSubdivision.card_le_biUnion (hL : IsCarriedSubdivision L B κ) {ρ : Finset ι}
    (hρ : ρ ∈ L) : ρ.card ≤ (ρ.biUnion κ).card :=
  hL.card_le (hL.biUnion_mem hρ) (mem_carriedSub_iff_biUnion.mpr ⟨hρ, Finset.Subset.rfl⟩)

theorem IsSpernerColoringWrt.image_subset {c : ι → β} (hc : IsSpernerColoringWrt L κ c)
    {ρ : Finset ι} {τ : Finset β} (hρ : ρ ∈ carriedSub L κ τ) : ρ.image c ⊆ τ := by
  intro b hb
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
  exact hρ.2 x hx (hc x (singleton_mem_of_mem hρ.1 hx))

/-- A face carried by `τ` but by no facet of `τ` (it has a vertex carried by a face containing
each vertex of `τ`) is not a boundary ridge of the piece over `τ`. -/
theorem IsCarriedSubdivision.not_isBoundaryRidge (hL : IsCarriedSubdivision L B κ) {τ : Finset β}
    (hτ : τ ∈ B) (h2 : 2 ≤ τ.card) {ρ : Finset ι} (hρ : ρ.biUnion κ = τ) :
    ¬ (carriedSub L κ τ).IsBoundaryRidge (τ.card - 1) ρ := by
  intro hb
  obtain ⟨b, hb, hρb⟩ :=
    (hL.mem_boundary_iff τ hτ h2 ρ).mp (mem_pseudomanifoldBoundary_of_isBoundaryRidge hb)
  have := (mem_carriedSub_iff_biUnion.mp hρb).2
  rw [hρ] at this
  exact Finset.notMem_erase b τ (this hb)

/-- A ridge carried by a facet `τ.erase b` of `τ` is a boundary ridge of the piece over `τ`. -/
theorem IsCarriedSubdivision.isBoundaryRidge_of_mem_erase (hL : IsCarriedSubdivision L B κ)
    {τ : Finset β} (hτ : τ ∈ B) (h2 : 2 ≤ τ.card) {b : β} (hb : b ∈ τ) {ρ : Finset ι}
    (hρ : ρ ∈ carriedSub L κ (τ.erase b)) (hcard : ρ.card = τ.card - 1) :
    (carriedSub L κ τ).IsBoundaryRidge (τ.card - 1) ρ :=
  isBoundaryRidge_of_mem_pseudomanifoldBoundary
    ((hL.mem_boundary_iff τ hτ h2 ρ).mpr ⟨b, hb, hρ⟩) hcard

end Facts

/-! ### Recoloring by a finite set of colors -/

section Recolor

variable [DecidableEq β]

/-- The colors in `A` (with `A.card = m`) are numbered `0, …, m - 1`, all other colors get the
color `m`. -/
noncomputable def recolor (A : Finset β) {m : ℕ} (h : A.card = m) (b : β) : Fin (m + 1) :=
  if hb : b ∈ A then Fin.castSucc (Fin.cast h (A.equivFin ⟨b, hb⟩)) else Fin.last m

variable {A : Finset β} {m : ℕ} (h : A.card = m)

theorem recolor_of_notMem {b : β} (hb : b ∉ A) : recolor A h b = Fin.last m := by
  simp [recolor, hb]

theorem recolor_ne_last {b : β} (hb : b ∈ A) : recolor A h b ≠ Fin.last m := by
  simp only [recolor, hb, dite_true]
  exact Fin.castSucc_ne_last _

theorem recolor_injOn : Set.InjOn (recolor A h) A := by
  intro a ha b hb hab
  simp only [recolor, Finset.mem_coe.mp ha, Finset.mem_coe.mp hb, dite_true] at hab
  have := A.equivFin.injective (Fin.cast_injective h (Fin.castSucc_injective _ hab))
  exact congrArg Subtype.val this

theorem recolor_injOn_insert {u : β} (hu : u ∉ A) : Set.InjOn (recolor A h) (insert u A) := by
  intro a ha b hb hab
  rcases Set.mem_insert_iff.mp ha with rfl | ha'
  · rcases Set.mem_insert_iff.mp hb with rfl | hb'
    · rfl
    · exact absurd (hab.symm.trans (recolor_of_notMem h hu)) (recolor_ne_last h (Finset.mem_coe.mp hb'))
  · rcases Set.mem_insert_iff.mp hb with rfl | hb'
    · exact absurd (hab.trans (recolor_of_notMem h hu)) (recolor_ne_last h (Finset.mem_coe.mp ha'))
    · exact recolor_injOn h ha' hb' hab

theorem image_recolor_eq_erase_iff (S : Finset β) :
    S.image (recolor A h) = Finset.univ.erase (Fin.last m) ↔ S = A := by
  constructor
  · intro hS
    have hSA : S ⊆ A := by
      intro b hb
      by_contra hbA
      have : recolor A h b ∈ S.image (recolor A h) := Finset.mem_image_of_mem _ hb
      rw [hS, recolor_of_notMem h hbA] at this
      exact Finset.notMem_erase _ _ this
    refine Finset.eq_of_subset_of_card_le hSA ?_
    have h1 := congrArg Finset.card hS
    rw [Finset.card_image_of_injOn ((recolor_injOn h).mono (by exact_mod_cast hSA)),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h1
    omega
  · rintro rfl
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro i hi
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_erase.mpr ⟨recolor_ne_last h hb, Finset.mem_univ _⟩
    · rw [Finset.card_image_of_injOn (recolor_injOn h),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, h]
      omega

theorem image_recolor_eq_univ_iff {u : β} (hu : u ∉ A) {S : Finset β} (hS : S ⊆ insert u A) :
    S.image (recolor A h) = Finset.univ ↔ S = insert u A := by
  constructor
  · intro hS'
    refine Finset.eq_of_subset_of_card_le hS ?_
    have h1 := Finset.card_image_le (s := S) (f := recolor A h)
    rw [hS', Finset.card_univ, Fintype.card_fin] at h1
    rw [Finset.card_insert_of_notMem hu, h]
    omega
  · rintro rfl
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_image_of_injOn (by rw [Finset.coe_insert]; exact recolor_injOn_insert h hu),
      Finset.card_univ,
      Fintype.card_fin, Finset.card_insert_of_notMem hu, h]

theorem coe_image_comp_recolor {c : ι → β} (ρ : Finset ι) :
    (recolor A h ∘ c) '' (ρ : Set ι) = (((ρ.image c).image (recolor A h) : Finset _) :
      Set (Fin (m + 1))) := by
  rw [Set.image_comp, Finset.coe_image, Finset.coe_image]

end Recolor

/-! ### Sperner's lemma for carried subdivisions -/

section Sperner

variable [DecidableEq β] {L : PreAbstractSimplicialComplex ι} {B : PreAbstractSimplicialComplex β}
  {κ : ι → Finset β} {c : ι → β}

/-- Sperner's lemma for carried subdivisions: for every face `τ` of `B`, a Sperner coloring
colors an odd number of facets of the piece of `L` over `τ` with exactly the colors of `τ`. -/
theorem IsCarriedSubdivision.odd_ncard_rainbow (hL : IsCarriedSubdivision L B κ)
    (hc : IsSpernerColoringWrt L κ c) {τ : Finset β} (hτ : τ ∈ B) :
    Odd (Set.ncard {ρ | ρ ∈ carriedSub L κ τ ∧ ρ.card = τ.card ∧ ρ.image c = τ}) := by
  obtain ⟨k, hk⟩ : ∃ k, τ.card = k + 1 :=
    ⟨τ.card - 1, by have := Finset.card_pos.mpr (nonempty_of_mem hτ); omega⟩
  induction k generalizing τ with
  | zero =>
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hk
    have hset : {ρ | ρ ∈ carriedSub L κ {b} ∧ ρ.card = ({b} : Finset β).card ∧
        ρ.image c = {b}} = (fun x : ι => ({x} : Finset ι)) ''
          {x | ({x} : Finset ι) ∈ carriedSub L κ {b}} := by
      ext ρ
      simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.card_singleton]
      constructor
      · rintro ⟨hρ, hcard, -⟩
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
        exact ⟨x, hρ, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        refine ⟨hx, Finset.card_singleton x, ?_⟩
        have := hc.image_subset hx
        rw [Finset.image_singleton] at this ⊢
        exact Finset.singleton_subset_singleton.mp this ▸ rfl
    rw [hset, Set.ncard_image_of_injective _ Finset.singleton_injective]
    exact hL.odd_vertices b hτ
  | succ k ih =>
    obtain ⟨u, hu⟩ := nonempty_of_mem hτ
    set A := τ.erase u with hA
    have hAcard : A.card = k + 1 := by rw [Finset.card_erase_of_mem hu, hk]; rfl
    have huA : u ∉ A := Finset.notMem_erase u τ
    have hτA : insert u A = τ := Finset.insert_erase hu
    have hAB : A ∈ B := mem_of_mem_of_subset hτ (Finset.erase_subset u τ)
      (Finset.card_pos.mp (by omega))
    have hτ2 : 2 ≤ τ.card := by omega
    have hτk : τ.card - 1 = k + 1 := by omega
    let c' : ι → Fin (k + 1 + 1) := recolor A hAcard ∘ c
    have hweak := hL.isWeakPseudomanifold τ hτ
    rw [hτk] at hweak
    have hfin : (carriedSub L κ τ).faces.Finite :=
      hL.finite.subset fun ρ hρ => hρ.1
    have hpar := ncard_isPanchromatic_mod_two_eq (by omega) hweak hfin c'
    have hset1 : {σ | σ ∈ carriedSub L κ τ ∧ IsPanchromatic (k + 1) c' σ} =
        {ρ | ρ ∈ carriedSub L κ τ ∧ ρ.card = τ.card ∧ ρ.image c = τ} := by
      ext σ
      simp only [Set.mem_ofPred_eq, isPanchromatic_iff]
      refine and_congr_right fun hσ => and_congr (by rw [hk]) ?_
      rw [coe_image_comp_recolor, ← Finset.coe_univ, Finset.coe_inj,
        image_recolor_eq_univ_iff hAcard huA (hτA.symm ▸ hc.image_subset hσ), hτA]
    have hset2 : {ρ | (carriedSub L κ τ).IsBoundaryRidge (k + 1) ρ ∧
        IsSpernerDoor (k + 1) c' ρ} =
        {ρ | ρ ∈ carriedSub L κ A ∧ ρ.card = A.card ∧ ρ.image c = A} := by
      ext ρ
      simp only [Set.mem_ofPred_eq, isSpernerDoor_iff]
      have hdoor : c' '' (ρ : Set ι) = Set.univ \ {Fin.last (k + 1)} ↔ ρ.image c = A := by
        rw [coe_image_comp_recolor, ← image_recolor_eq_erase_iff hAcard, ← Finset.coe_inj,
          Finset.coe_erase, Finset.coe_univ]
      rw [hdoor]
      constructor
      · rintro ⟨hb, hcard, himg⟩
        rw [← hτk] at hb
        obtain ⟨b, hbτ, hρb⟩ := (hL.mem_boundary_iff τ hτ hτ2 ρ).mp
          (mem_pseudomanifoldBoundary_of_isBoundaryRidge hb)
        have hsub := hc.image_subset hρb
        rw [himg] at hsub
        have hbu : b = u := by
          by_contra hne
          have : b ∈ A := Finset.mem_erase.mpr ⟨hne, hbτ⟩
          exact Finset.notMem_erase b τ (hsub this)
        subst hbu
        exact ⟨hρb, by rw [hcard, hAcard], himg⟩
      · rintro ⟨hρ, hcard, himg⟩
        refine ⟨?_, by rw [hcard, hAcard], himg⟩
        have := hL.isBoundaryRidge_of_mem_erase hτ hτ2 hu hρ (by rw [hcard, hAcard, hτk])
        rwa [hτk] at this
    rw [hset1, hset2] at hpar
    have hodd := ih hAB hAcard
    rw [Nat.odd_iff] at hodd ⊢
    omega

/-- **Lemma 4.6 of arXiv:1701.04955.** Let `K` be a finite weak `(n + 1)`-pseudomanifold whose
boundary is a carried subdivision of a pure `n`-dimensional complex `B`, with a Sperner coloring
`c`. For every facet `σ` of `B` there is a rainbow facet of `K` whose colors contain those of
`σ`. -/
theorem exists_rainbowFacet_superset {K : PreAbstractSimplicialComplex ι} {n : ℕ}
    (hK : K.IsWeakPseudomanifold (n + 1)) (hKfin : K.faces.Finite) (hB : B.IsPure n)
    (hL : IsCarriedSubdivision (K.pseudomanifoldBoundary (n + 1)) B κ)
    (hc : IsSpernerColoringWrt (K.pseudomanifoldBoundary (n + 1)) κ c) {σ : Finset β}
    (hσ : σ ∈ B) (hσcard : σ.card = n + 1) :
    ∃ F, IsRainbowFacet K (n + 1) c F ∧ σ ⊆ F.image c := by
  let c' : ι → Fin (n + 1 + 1) := recolor σ hσcard ∘ c
  have hpar := ncard_isPanchromatic_mod_two_eq (by omega) hK hKfin c'
  have hdoors : {ρ | K.IsBoundaryRidge (n + 1) ρ ∧ IsSpernerDoor (n + 1) c' ρ} =
      {ρ | ρ ∈ carriedSub (K.pseudomanifoldBoundary (n + 1)) κ σ ∧ ρ.card = σ.card ∧
        ρ.image c = σ} := by
    ext ρ
    simp only [Set.mem_ofPred_eq, isSpernerDoor_iff]
    have hdoor : c' '' (ρ : Set ι) = Set.univ \ {Fin.last (n + 1)} ↔ ρ.image c = σ := by
      rw [coe_image_comp_recolor, ← image_recolor_eq_erase_iff hσcard, ← Finset.coe_inj,
        Finset.coe_erase, Finset.coe_univ]
    rw [hdoor]
    constructor
    · rintro ⟨hb, hcard, himg⟩
      have hρ := mem_pseudomanifoldBoundary_of_isBoundaryRidge hb
      obtain ⟨τ, hτ, hsub⟩ := hL.exists_carrier ρ hρ
      have hστ : σ ⊆ τ := by
        rw [← himg]
        exact hc.image_subset ⟨hρ, hsub⟩
      have hτσ : τ = σ := (Finset.eq_of_subset_of_card_le hστ
        (by rw [hσcard]; exact hB.card_le hτ)).symm
      subst hτσ
      exact ⟨⟨hρ, hsub⟩, by rw [hcard, hσcard], himg⟩
    · rintro ⟨hρ, hcard, himg⟩
      exact ⟨isBoundaryRidge_of_mem_pseudomanifoldBoundary hρ.1 (by rw [hcard, hσcard]),
        by rw [hcard, hσcard], himg⟩
  rw [hdoors] at hpar
  have hodd := hL.odd_ncard_rainbow hc hσ
  have hpan : Odd (Set.ncard {F | F ∈ K ∧ IsPanchromatic (n + 1) c' F}) := by
    rw [Nat.odd_iff] at hodd ⊢
    omega
  obtain ⟨F, hFK, hFp⟩ := Set.nonempty_of_ncard_ne_zero (fun h0 => by
    rw [h0] at hpan
    exact Nat.not_odd_zero hpan)
  rw [isPanchromatic_iff, coe_image_comp_recolor, ← Finset.coe_univ, Finset.coe_inj] at hFp
  obtain ⟨hFcard, hFimg⟩ := hFp
  have hσF : σ ⊆ F.image c := by
    intro b hb
    have hmem : recolor σ hσcard b ∈ (F.image c).image (recolor σ hσcard) :=
      hFimg ▸ Finset.mem_univ _
    obtain ⟨y, hy, hyb⟩ := Finset.mem_image.mp hmem
    have hyσ : y ∈ σ := by
      by_contra hyσ
      exact recolor_ne_last hσcard hb (hyb ▸ recolor_of_notMem hσcard hyσ)
    rwa [← recolor_injOn hσcard hyσ hb hyb]
  refine ⟨F, ⟨hFK, hFcard, ?_⟩, hσF⟩
  have h1 := Finset.card_image_le (s := F.image c) (f := recolor σ hσcard)
  have h2 := Finset.card_image_le (s := F) (f := c)
  rw [hFimg, Finset.card_univ, Fintype.card_fin] at h1
  omega

end Sperner

/-! ### Gluing pieces along a weak pseudomanifold of `B` -/

section Gluing

variable [DecidableEq β] {L : PreAbstractSimplicialComplex ι} {B : PreAbstractSimplicialComplex β}
  {κ : ι → Finset β}

/-- **Gluing.** Let `L` be a carried subdivision of a pure `n`-dimensional complex `B`, and let `X`
be a vertex set such that the faces of `B` inside `X` form a weak `n`-pseudomanifold. Then the
faces of `L` carried inside `X` form a weak `n`-pseudomanifold, and its boundary ridges are the
ridges carried by boundary ridges of the faces of `B` inside `X`. -/
theorem IsCarriedSubdivision.isWeakPseudomanifold_carriedSub_restrictTo
    (hL : IsCarriedSubdivision L B κ) {n : ℕ} (hB : B.IsPure n) {X : Finset β}
    (hX : (restrictTo B X).IsWeakPseudomanifold n) :
    (carriedSub L κ X).IsWeakPseudomanifold n ∧ ∀ ρ,
      (carriedSub L κ X).IsBoundaryRidge n ρ ↔
        ρ ∈ carriedSub L κ X ∧ ρ.card = n ∧
          (restrictTo B X).IsBoundaryRidge n (ρ.biUnion κ) := by
  set M := carriedSub L κ X with hM
  -- facets of `L` are carried by facets of `B`
  have hfacet : ∀ {F : Finset ι}, F ∈ L → F.card = n + 1 → (F.biUnion κ).card = n + 1 := by
    intro F hF hFc
    have h1 := hL.card_le_biUnion hF
    have h2 := hB.card_le (hL.biUnion_mem hF)
    omega
  have hmemM : ∀ {ρ : Finset ι}, ρ ∈ M ↔ ρ ∈ L ∧ ρ.biUnion κ ⊆ X :=
    fun {_} => mem_carriedSub_iff_biUnion
  -- a ridge `ρ` carried by a facet `μ'` but not carried by `μ'` exactly lies in one facet
  have hsingle : ∀ {ρ : Finset ι} {μ' : Finset β}, μ' ∈ B → μ'.card = n + 1 →
      ρ ∈ carriedSub L κ μ' → ρ.card = n → ρ.biUnion κ ≠ μ' →
      ((carriedSub L κ μ').incidentFacets n ρ).encard = 1 := by
    intro ρ μ' hμ' hμ'c hρ hρc hne
    have hn : 1 ≤ n := hρc ▸ Finset.card_pos.mpr (nonempty_of_mem hρ)
    have hsub := (mem_carriedSub_iff_biUnion.mp hρ).2
    obtain ⟨b, hbμ', hbρ⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, hne⟩)
    have hρb : ρ ∈ carriedSub L κ (μ'.erase b) :=
      mem_carriedSub_iff_biUnion.mpr ⟨hρ.1, fun y hy =>
        Finset.mem_erase.mpr ⟨fun h => hbρ (h ▸ hy), hsub hy⟩⟩
    have := hL.isBoundaryRidge_of_mem_erase hμ' (by omega) hbμ' hρb (by omega)
    rw [hμ'c, Nat.add_sub_cancel] at this
    exact (isBoundaryRidge_iff.mp this).2
  -- the ridge count
  have hcount : ∀ {ρ : Finset ι}, ρ ∈ M → ρ.card = n →
      ((ρ.biUnion κ).card = n + 1 ∧ (M.incidentFacets n ρ).encard = 2) ∨
      ((ρ.biUnion κ).card = n ∧ (M.incidentFacets n ρ).encard =
        ((restrictTo B X).incidentFacets n (ρ.biUnion κ)).encard) := by
    intro ρ hρ hρc
    have hn : 1 ≤ n := hρc ▸ Finset.card_pos.mpr (nonempty_of_mem hρ)
    set μ := ρ.biUnion κ with hμ
    have hμB : μ ∈ B := hL.biUnion_mem (hmemM.mp hρ).1
    have hμX : μ ⊆ X := (hmemM.mp hρ).2
    have hle1 : n ≤ μ.card := hρc ▸ hL.card_le_biUnion (hmemM.mp hρ).1
    have hle2 : μ.card ≤ n + 1 := hB.card_le hμB
    -- an incident facet is carried by a facet of `B` inside `X` containing `μ`
    have hinc : ∀ F ∈ M.incidentFacets n ρ, F.biUnion κ ∈ B ∧ F.biUnion κ ⊆ X ∧
        μ ⊆ F.biUnion κ ∧ (F.biUnion κ).card = n + 1 := by
      intro F hF
      obtain ⟨hF, hρF, hFc⟩ := mem_incidentFacets_iff.mp hF
      exact ⟨hL.biUnion_mem (hmemM.mp hF).1, (hmemM.mp hF).2,
        Finset.biUnion_subset_biUnion_of_subset_left κ hρF, hfacet (hmemM.mp hF).1 hFc⟩
    rcases (by omega : μ.card = n + 1 ∨ μ.card = n) with hμc | hμc
    · left
      refine ⟨hμc, ?_⟩
      have heq : M.incidentFacets n ρ = (carriedSub L κ μ).incidentFacets n ρ := by
        ext F
        constructor
        · intro hF
          obtain ⟨-, -, hμF, hFc⟩ := hinc F hF
          obtain ⟨hF', hρF, hFc'⟩ := mem_incidentFacets_iff.mp hF
          have : F.biUnion κ = μ := (Finset.eq_of_subset_of_card_le hμF (by omega)).symm
          exact mem_incidentFacets_iff.mpr
            ⟨mem_carriedSub_iff_biUnion.mpr ⟨hF'.1, this.le⟩, hρF, hFc'⟩
        · intro hF
          obtain ⟨hF', hρF, hFc⟩ := mem_incidentFacets_iff.mp hF
          exact mem_incidentFacets_iff.mpr ⟨carriedSub_mono hμX hF', hρF, hFc⟩
      have hweak := hL.isWeakPseudomanifold μ hμB
      rw [hμc, Nat.add_sub_cancel] at hweak
      have hρμ : ρ ∈ carriedSub L κ μ := mem_carriedSub_iff_biUnion.mpr ⟨(hmemM.mp hρ).1,
        Finset.Subset.rfl⟩
      have hnb := hL.not_isBoundaryRidge hμB (by omega) hμ.symm
      rw [hμc, Nat.add_sub_cancel] at hnb
      have hint := (hweak.isBoundaryRidge_or_isInteriorRidge
        (isRidge_iff.mpr ⟨hρμ, hρc⟩)).resolve_left hnb
      rw [heq]
      exact (isInteriorRidge_iff.mp hint).2
    · right
      refine ⟨hμc, ?_⟩
      let g : Finset ι → Finset β := fun F => F.biUnion κ
      have himage : g '' (M.incidentFacets n ρ) = (restrictTo B X).incidentFacets n μ := by
        ext μ'
        constructor
        · rintro ⟨F, hF, rfl⟩
          obtain ⟨h1, h2, h3, h4⟩ := hinc F hF
          exact mem_incidentFacets_iff.mpr ⟨⟨h1, h2⟩, h3, h4⟩
        · intro hμ'
          obtain ⟨⟨hμ'B, hμ'X⟩, hμμ', hμ'c⟩ := mem_incidentFacets_iff.mp hμ'
          have hρμ' : ρ ∈ carriedSub L κ μ' :=
            mem_carriedSub_iff_biUnion.mpr ⟨(hmemM.mp hρ).1, hμμ'⟩
          have hne : μ ≠ μ' := fun h => by rw [h] at hμc; omega
          obtain ⟨F, hFset⟩ := Set.encard_eq_one.mp (hsingle hμ'B hμ'c hρμ' hρc hne)
          have hF : F ∈ (carriedSub L κ μ').incidentFacets n ρ := hFset ▸ rfl
          obtain ⟨hFμ', hρF, hFc⟩ := mem_incidentFacets_iff.mp hF
          refine ⟨F, mem_incidentFacets_iff.mpr ⟨carriedSub_mono hμ'X hFμ', hρF, hFc⟩, ?_⟩
          exact Finset.eq_of_subset_of_card_le (mem_carriedSub_iff_biUnion.mp hFμ').2
            (by rw [hμ'c, hfacet hFμ'.1 hFc])
      have hinj : Set.InjOn g (M.incidentFacets n ρ) := by
        intro F₁ hF₁ F₂ hF₂ h12
        obtain ⟨hB₁, -, hμ₁, hc₁⟩ := hinc F₁ hF₁
        have hρμ' : ρ ∈ carriedSub L κ (F₁.biUnion κ) :=
          mem_carriedSub_iff_biUnion.mpr ⟨(hmemM.mp hρ).1, hμ₁⟩
        have hne : μ ≠ F₁.biUnion κ := fun h => by rw [← h] at hc₁; omega
        have hone := hsingle hB₁ hc₁ hρμ' hρc hne
        have hmem : ∀ F ∈ M.incidentFacets n ρ, F.biUnion κ = F₁.biUnion κ →
            F ∈ (carriedSub L κ (F₁.biUnion κ)).incidentFacets n ρ := by
          intro F hF hgF
          obtain ⟨hF', hρF, hFc⟩ := mem_incidentFacets_iff.mp hF
          exact mem_incidentFacets_iff.mpr
            ⟨mem_carriedSub_iff_biUnion.mpr ⟨hF'.1, hgF.le⟩, hρF, hFc⟩
        obtain ⟨F, hFset⟩ := Set.encard_eq_one.mp hone
        have e1 := hmem F₁ hF₁ rfl
        have e2 := hmem F₂ hF₂ h12.symm
        rw [hFset] at e1 e2
        exact e1.trans e2.symm
      rw [← himage, hinj.encard_image]
  constructor
  · refine isWeakPseudomanifold_iff.mpr ⟨isPure_iff.mpr fun ρ hρ => ?_, fun ρ hρ => ?_⟩
    · have hμ : ρ.biUnion κ ∈ restrictTo B X :=
        ⟨hL.biUnion_mem (hmemM.mp hρ).1, (hmemM.mp hρ).2⟩
      obtain ⟨μ', ⟨hμ'B, hμ'X⟩, hμμ', hμ'c⟩ := hX.isPure.exists_coface hμ
      have hweak := hL.isWeakPseudomanifold μ' hμ'B
      rw [hμ'c, Nat.add_sub_cancel] at hweak
      obtain ⟨F, hF, hρF, hFc⟩ := hweak.isPure.exists_coface
        (mem_carriedSub_iff_biUnion.mpr ⟨(hmemM.mp hρ).1, hμμ'⟩)
      exact ⟨F, carriedSub_mono hμ'X hF, hρF, hFc⟩
    · obtain ⟨hρM, hρc⟩ := isRidge_iff.mp hρ
      rcases hcount hρM hρc with ⟨-, h⟩ | ⟨hμc, h⟩
      · rw [h]
      · rw [h]
        exact (isWeakPseudomanifold_iff.mp hX).2 (isRidge_iff.mpr
          ⟨⟨hL.biUnion_mem (hmemM.mp hρM).1, (hmemM.mp hρM).2⟩, hμc⟩)
  · intro ρ
    constructor
    · intro hb
      obtain ⟨hρr, h1⟩ := isBoundaryRidge_iff.mp hb
      obtain ⟨hρ, hρc⟩ := isRidge_iff.mp hρr
      refine ⟨hρ, hρc, ?_⟩
      rcases hcount hρ hρc with ⟨-, h⟩ | ⟨hμc, h⟩
      · rw [h] at h1
        exact absurd h1 (by decide)
      · exact isBoundaryRidge_iff.mpr ⟨isRidge_iff.mpr
          ⟨⟨hL.biUnion_mem (hmemM.mp hρ).1, (hmemM.mp hρ).2⟩, hμc⟩, h ▸ h1⟩
    · rintro ⟨hρ, hρc, hb⟩
      obtain ⟨hμr, h1⟩ := isBoundaryRidge_iff.mp hb
      refine isBoundaryRidge_iff.mpr ⟨isRidge_iff.mpr ⟨hρ, hρc⟩, ?_⟩
      rcases hcount hρ hρc with ⟨h, -⟩ | ⟨-, h⟩
      · have := (isRidge_iff.mp hμr).2
        omega
      · rw [h]
        exact h1

end Gluing

end TopComb.Pseudomanifold
