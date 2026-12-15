module

public import PaperLib.AlgebraicTopology.SimplicialComplex.SimplicialQuotient
public import TauCeti.AlgebraicTopology.SimplicialComplex.Restriction

@[expose] public section

/-!
# Simplicial `G`-complexes and regular actions

Bredon, *Introduction to Compact Transformation Groups*, Section III.1 (pp. 114–117). A group `G`
acts simplicially on an abstract simplicial complex `K` on the vertex type `V` when it acts on `V`
and every `g` sends faces to faces (`AbstractSimplicialComplex.IsSimplicialAction`, vendored from
PaperLib). This file adds:

* `Smith.ConditionA K G`, `Smith.ConditionA' K G`: conditions (A) and (A′) of pp. 115–116
  (`g` fixes `s ∩ g s` pointwise; if `v` and `g v` lie in one face then `g v = v`), equivalent
  for simplicial actions (`Smith.conditionA_iff_conditionA'`).
* `Smith.ConditionB K H`: condition (B) of p. 115 for the action of a subgroup `H`, phrased with
  one group element per vertex of a face `s` and a face `t` containing the translated vertices;
  `Smith.conditionB_iff_image` is the form with the translated face itself.
* `Smith.IsRegularAction K G`: Definition III.1.2, a simplicial action with (B) for every
  subgroup.
* Proposition III.1.1: the action on the barycentric subdivision satisfies (A)
  (`Smith.conditionA_barycentricSubdivision`), and (A) on `K` gives (B) on the subdivision for
  every subgroup (`Smith.conditionB_barycentricSubdivision`); hence the action on the second
  subdivision is regular (`Smith.isRegularAction_sd_sd`).
* `Smith.fixedComplex K G`: the fixed complex `K^G` on the fixed vertices, whose faces are the
  faces of `K` fixed pointwise; `Smith.fixedSubcomplex K G` is the same set of faces as a
  subcomplex on `V`. `Smith.preQuotient L G`: the image `L/G` of a subcomplex in the orbit
  space; `K/G` itself is the vendored `AbstractSimplicialComplex.quotient`.
* `Smith.IsInvariant L G`: invariant subcomplexes.
* `Smith.ConditionB.exists_smul_eq_of_image_eq`: for a regular action the faces of `K` over one
  face of `K/G` form one orbit (p. 117).
-/

noncomputable section

open Finset TauCeti TauCeti.SetLike AbstractSimplicialComplex

namespace TopComb.Smith

variable {V : Type*}

section Conditions

variable (K : AbstractSimplicialComplex V) (G : Type*) [Group G] [MulAction G V]

/-- Condition (A) of Bredon, p. 115: for every `g` and every face `s`, `g` fixes `s ∩ g s`
pointwise. -/
def ConditionA : Prop :=
  ∀ (g : G) ⦃s : Finset V⦄, s ∈ K → ∀ v ∈ s, (∃ w ∈ s, g • w = v) → g • v = v

/-- Condition (A′) of Bredon, p. 116: if `v` and `g v` lie in one face, then `g v = v`. -/
def ConditionA' : Prop :=
  ∀ (g : G) ⦃s : Finset V⦄, s ∈ K → ∀ v ∈ s, g • v ∈ s → g • v = v

variable {G} in
/-- Condition (B) of Bredon, p. 115, for the action of a subgroup `H`: if `s` is a face and the
translates `f v • v` (`v ∈ s`, `f v ∈ H`) lie in a face `t`, then one element of `H` moves every
vertex of `s` as `f` does. The book lists the vertices `v₀, …, vₙ` and the elements
`g₀, …, gₙ`; repeated vertices reduce to this form by (A′), which (B) implies
(`Smith.ConditionB.conditionA'`). -/
def ConditionB (H : Subgroup G) : Prop :=
  ∀ ⦃s : Finset V⦄, s ∈ K → ∀ ⦃t : Finset V⦄, t ∈ K → ∀ f : V → H,
    (∀ v ∈ s, (f v : G) • v ∈ t) → ∃ h : H, ∀ v ∈ s, (h : G) • v = (f v : G) • v

/-- **Definition III.1.2** (Bredon, p. 116): a simplicial action is *regular* if condition (B)
holds for the action of every subgroup. -/
class IsRegularAction : Prop extends K.IsSimplicialAction G where
  /-- Condition (B) for every subgroup. -/
  conditionB : ∀ H : Subgroup G, ConditionB K H

end Conditions

section ConditionLemmas

variable {K : AbstractSimplicialComplex V} {G : Type*} [Group G] [MulAction G V]

/-- (A) and (A′) are equivalent for simplicial actions (Bredon, p. 116). -/
theorem conditionA_iff_conditionA' [K.IsSimplicialAction G] :
    ConditionA K G ↔ ConditionA' K G := by
  constructor
  · intro hA g s hs v hv hgv
    have h := hA g hs (g • v) hgv ⟨v, hv, rfl⟩
    exact (MulAction.injective g h)
  · intro hA' g s hs v hv ⟨w, hw, hwv⟩
    have hgs := IsSimplicialAction.smul_mem (K := K) g hs
    refine hA' g hgs v ?_ ?_
    · rw [← hwv]; exact Finset.mem_map_of_mem _ hw
    · exact Finset.mem_map_of_mem _ hv

/-- Condition (A′) for `G` gives (A′) for every subgroup. -/
theorem ConditionA'.subgroup (h : ConditionA' K G) (H : Subgroup G) : ConditionA' K H :=
  fun g _ hs v hv hgv => h (g : G) hs v hv hgv

/-- Under (A′) a face fixed by `g` is fixed pointwise. -/
theorem ConditionA'.smul_eq_of_map_eq (h : ConditionA' K G) {g : G} {s : Finset V}
    (hs : s ∈ K) (hgs : s.map ⟨(g • ·), MulAction.injective g⟩ = s) : ∀ v ∈ s, g • v = v :=
  fun v hv => h g hs v hv (hgs ▸ Finset.mem_map_of_mem _ hv)

/-- Under (A′), distinct vertices of a face lie in distinct orbits. -/
theorem ConditionA'.eq_of_orbitRel (h : ConditionA' K G) {s : Finset V} (hs : s ∈ K)
    {v w : V} (hv : v ∈ s) (hw : w ∈ s) (hvw : MulAction.orbitRel G V v w) : v = w := by
  obtain ⟨g, rfl⟩ := hvw
  exact h g hs w hw hv

/-- Under (A′) the orbit map is injective on every face. -/
theorem ConditionA'.injOn_mk (h : ConditionA' K G) {s : Finset V} (hs : s ∈ K) :
    Set.InjOn (orbitQuotMk G) (s : Set V) := fun _ hv _ hw hvw =>
  h.eq_of_orbitRel hs hv hw (Quotient.exact hvw)

/-- (B) for a subgroup implies (A′) for that subgroup (Bredon, p. 116). -/
theorem ConditionB.conditionA' {H : Subgroup G} (hB : ConditionB K H) : ConditionA' K H := by
  classical
  intro g s hs v hv hgv
  by_contra hne
  obtain ⟨h, hh⟩ := hB hs hs (fun w => if w = v then g else 1) fun w hw => by
    by_cases hwv : w = v
    · subst hwv; simpa [Subgroup.smul_def] using hgv
    · simpa [hwv] using hw
  have h1 := hh v hv
  have h2 := hh (g • v) hgv
  simp only [ite_true] at h1
  simp only [hne, ↓reduceIte, Subgroup.coe_one, one_smul] at h2
  apply hne
  have : (h : G) • v = (h : G) • (g • v) := by rw [h2, h1]; rfl
  exact (MulAction.injective (h : G) this).symm

/-- A regular action satisfies (A′). -/
theorem IsRegularAction.conditionA' [IsRegularAction K G] : ConditionA' K G := by
  have h := (IsRegularAction.conditionB (K := K) (G := G) ⊤).conditionA'
  exact fun g s hs v hv hgv => h ⟨g, Subgroup.mem_top g⟩ hs v hv hgv

/-- A regular action satisfies (A). -/
theorem IsRegularAction.conditionA [IsRegularAction K G] : ConditionA K G :=
  conditionA_iff_conditionA'.mpr IsRegularAction.conditionA'

/-- (B) for a subgroup of a subgroup `H` follows from (B) for its image in `G`. -/
theorem ConditionB.of_map {H : Subgroup G} {H' : Subgroup H}
    (hB : ConditionB K (H'.map H.subtype)) : ConditionB K H' := by
  intro s hs t ht f hf
  obtain ⟨⟨h, hmem⟩, hh⟩ := hB hs ht
    (fun v => ⟨((f v : H) : G), Subgroup.mem_map_of_mem _ (f v).2⟩) hf
  obtain ⟨h', hh', rfl⟩ := Subgroup.mem_map.mp hmem
  exact ⟨⟨h', hh'⟩, hh⟩

/-- **A regular action is regular for every subgroup.** -/
instance IsRegularAction.subgroup [IsRegularAction K G] (H : Subgroup G) :
    IsRegularAction K H where
  conditionB _ := ConditionB.of_map (IsRegularAction.conditionB _)

/-- Condition (B) with the translated face itself in place of a face containing it. -/
theorem conditionB_iff_image [DecidableEq V] (H : Subgroup G) :
    ConditionB K H ↔ ∀ ⦃s : Finset V⦄, s ∈ K → ∀ f : V → H,
      s.image (fun v => (f v : G) • v) ∈ K → ∃ h : H, ∀ v ∈ s, (h : G) • v = (f v : G) • v := by
  constructor
  · intro hB s hs f hf
    exact hB hs hf f fun v hv => Finset.mem_image_of_mem _ hv
  · intro hB s hs t ht f hft
    refine hB hs f (K.isRelLowerSet_faces.mem_of_le ht ?_ ?_)
    · intro w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      exact hft v hv
    · exact Finset.image_nonempty.mpr (K.isRelLowerSet_faces hs).1

/-- **The faces over a face of `K/G` form one orbit** (Bredon, p. 117): under (B) for the whole
group, two faces of `K` with the same image in the orbit space are translates of each other. -/
theorem ConditionB.exists_smul_eq_of_image_eq [DecidableEq V]
    [DecidableEq (MulAction.orbitRel.Quotient G V)] (hB : ConditionB K (⊤ : Subgroup G))
    {s t : Finset V} (hs : s ∈ K) (ht : t ∈ K)
    (hst : s.image (orbitQuotMk G) = t.image (orbitQuotMk G)) :
    ∃ g : G, s.image (g • ·) = t := by
  have hA' : ConditionA' K G := by
    have h := hB.conditionA'
    exact fun g s hs v hv hgv => h ⟨g, Subgroup.mem_top g⟩ hs v hv hgv
  have hsel : ∀ v ∈ s, ∃ g : G, g • v ∈ t := fun v hv => by
    obtain ⟨w, hw, hwv⟩ :=
      Finset.mem_image.mp (hst ▸ Finset.mem_image_of_mem (orbitQuotMk G) hv)
    obtain ⟨g, hg⟩ := Quotient.exact hwv
    simp only at hg
    exact ⟨g, by rw [hg]; exact hw⟩
  classical
  let f : V → (⊤ : Subgroup G) := fun v =>
    if hv : v ∈ s then ⟨(hsel v hv).choose, Subgroup.mem_top _⟩ else 1
  have hf : ∀ v ∈ s, (f v : G) • v ∈ t := fun v hv => by
    simp only [f, hv, dite_true]; exact (hsel v hv).choose_spec
  obtain ⟨⟨g, _⟩, hg⟩ := hB hs ht f hf
  refine ⟨g, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    rw [hg v hv]; exact hf v hv
  · have hinj : Set.InjOn (orbitQuotMk G) (t : Set V) := hA'.injOn_mk ht
    have hinj' : Set.InjOn (orbitQuotMk G) (s : Set V) := hA'.injOn_mk hs
    rw [← Finset.card_image_of_injOn hinj, ← hst, Finset.card_image_of_injOn hinj',
      Finset.card_image_of_injective _ (MulAction.injective g)]

end ConditionLemmas

section Subdivision

variable {K : AbstractSimplicialComplex V} {G : Type*} [Group G] [MulAction G V]

/-- Every face of the barycentric subdivision, a chain of faces, has a largest member. -/
theorem exists_max_of_mem_barycentricSubdivision {ρ : Finset (Face K)}
    (hρ : ρ ∈ K.barycentricSubdivision) : ∃ σ ∈ ρ, ∀ τ ∈ ρ, τ.1 ⊆ σ.1 := by
  classical
  obtain ⟨σ, hσ, hmax⟩ := Finset.exists_max_image ρ (fun τ => τ.1.card)
    (TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp hρ).1
  refine ⟨σ, hσ, fun τ hτ => ?_⟩
  rcases TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
      hρ hτ hσ with h | h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h (hmax τ hτ)).symm.subset

/-- The action on faces moves a face into itself only if it fixes it: faces of one chain of the
barycentric subdivision have distinct cardinalities. -/
private theorem smul_face_eq_of_mem_chain [K.IsSimplicialAction G] {g : G}
    {ρ : Finset (Face K)} (hρ : ρ ∈ K.barycentricSubdivision) {σ : Face K}
    (hσ : σ ∈ ρ) (hgσ : (letI := faceMulAction K G; g • σ) ∈ ρ) :
    (letI := faceMulAction K G; g • σ) = σ := by
  let _ := faceMulAction K G
  have hcard : (g • σ).1.card = σ.1.card := Finset.card_map _
  apply Subtype.ext
  rcases TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
      hρ hgσ hσ with h | h
  · exact Finset.eq_of_subset_of_card_le h hcard.ge
  · exact (Finset.eq_of_subset_of_card_le h hcard.le).symm

/-- **Proposition III.1.1, first part** (Bredon, p. 116): the action induced on the barycentric
subdivision satisfies (A′), hence (A). -/
theorem conditionA'_barycentricSubdivision [K.IsSimplicialAction G] :
    letI := faceMulAction K G
    ConditionA' K.barycentricSubdivision G := by
  let _ := faceMulAction K G
  intro g ρ hρ σ hσ hgσ
  exact smul_face_eq_of_mem_chain hρ hσ hgσ

/-- **Proposition III.1.1, first part** (Bredon, p. 116), in the form (A). -/
theorem conditionA_barycentricSubdivision [K.IsSimplicialAction G] :
    letI := faceMulAction K G
    ConditionA K.barycentricSubdivision G := by
  let _ := faceMulAction K G
  have : K.barycentricSubdivision.IsSimplicialAction G :=
    IsSimplicialAction.barycentricSubdivision
  exact conditionA_iff_conditionA'.mpr conditionA'_barycentricSubdivision

/-- The induction of Proposition III.1.1, second part: (A) on `K` gives (B) on the barycentric
subdivision for chains of every size. -/
private theorem conditionB_barycentricSubdivision_aux [K.IsSimplicialAction G]
    (hA : ConditionA K G) (H : Subgroup G) :
    letI := faceMulAction K G
    ∀ (n : ℕ) (ρ : Finset (Face K)), ρ.card = n → ρ ∈ K.barycentricSubdivision →
      ∀ τ ∈ K.barycentricSubdivision, ∀ f : Face K → H, (∀ σ ∈ ρ, (f σ : G) • σ ∈ τ) →
        ∃ h : H, ∀ σ ∈ ρ, (h : G) • σ = (f σ : G) • σ := by
  let _ := faceMulAction K G
  have hsd : K.barycentricSubdivision.IsSimplicialAction G :=
    IsSimplicialAction.barycentricSubdivision
  intro n
  induction n with
  | zero =>
    intro ρ hρc hρ
    exact absurd (Finset.card_eq_zero.mp hρc ▸ (K.barycentricSubdivision.isRelLowerSet_faces
      hρ).1) Finset.not_nonempty_empty
  | succ n ih =>
    intro ρ hρc hρ τ hτ f hf
    classical
    -- the largest face of the chain
    obtain ⟨σm, hσm, hmax⟩ := exists_max_of_mem_barycentricSubdivision hρ
    by_cases hn : n = 0
    · subst hn
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hρc
      exact ⟨f a, fun σ hσ => by rw [Finset.mem_singleton.mp hσ]⟩
    set ρ' := ρ.erase σm with hρ'
    have hρ'c : ρ'.card = n := by rw [Finset.card_erase_of_mem hσm, hρc]; rfl
    have hρ'ne : ρ'.Nonempty := Finset.card_pos.mp (by omega)
    have hρ'mem : ρ' ∈ K.barycentricSubdivision :=
      K.barycentricSubdivision.isRelLowerSet_faces.mem_of_le hρ (Finset.erase_subset _ _) hρ'ne
    obtain ⟨g, hg⟩ := ih ρ' hρ'c hρ'mem τ hτ f fun σ hσ => hf σ (Finset.mem_of_mem_erase hσ)
    -- the translate of `τ` by `g⁻¹` contains `ρ'` and `g' σm`, with `g' = g⁻¹ (f σm)`
    set g' : G := (g : G)⁻¹ * (f σm : G) with hg'
    have hτ' := IsSimplicialAction.smul_mem (K := K.barycentricSubdivision) ((g : G)⁻¹) hτ
    have hmemτ' : ∀ x : Face K, (g : G) • x ∈ τ →
        x ∈ τ.map ⟨(((g : G)⁻¹) • ·), MulAction.injective _⟩ := fun x hx =>
      Finset.mem_map.mpr ⟨(g : G) • x, hx, inv_smul_smul _ _⟩
    have hg'σm : g' • σm ∈ τ.map ⟨(((g : G)⁻¹) • ·), MulAction.injective _⟩ :=
      hmemτ' _ (by rw [hg', mul_smul, smul_inv_smul]; exact hf σm hσm)
    have hσmcard : (g' • σm).1.card = σm.1.card := Finset.card_map _
    -- every face of the chain below `σm` lies in `σm ∩ g' σm`, which `g'` fixes pointwise
    have hfix : ∀ σ ∈ ρ', g' • σ = σ := by
      intro σ hσ
      have hσρ := Finset.mem_of_mem_erase hσ
      have hσne : σ ≠ σm := Finset.ne_of_mem_erase hσ
      have hστ' : σ ∈ τ.map ⟨(((g : G)⁻¹) • ·), MulAction.injective _⟩ :=
        hmemτ' σ (by rw [hg σ hσ]; exact hf σ hσρ)
      have hσsub : σ.1 ⊆ σm.1 := hmax σ hσρ
      have hσlt : σ.1.card < σm.1.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hσsub, fun h => hσne (Subtype.ext h)⟩)
      have hσsub' : σ.1 ⊆ (g' • σm).1 := by
        rcases TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
            hτ' hστ' hg'σm with h | h
        · exact h
        · exact absurd (Finset.card_le_card h) (by omega)
      apply Subtype.ext
      show σ.1.map ⟨(g' • ·), MulAction.injective g'⟩ = σ.1
      refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_map _).ge
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
      have hvm : v ∈ σm.1 := hσsub hv
      have hvg : ∃ w ∈ σm.1, g' • w = v := by
        obtain ⟨w, hw, hwv⟩ := Finset.mem_map.mp (hσsub' hv)
        exact ⟨w, hw, hwv⟩
      change g' • v ∈ σ.1
      rw [hA g' σm.2 v hvm hvg]; exact hv
    refine ⟨f σm, fun σ hσ => ?_⟩
    by_cases hσm' : σ = σm
    · rw [hσm']
    · have hσ' : σ ∈ ρ' := Finset.mem_erase.mpr ⟨hσm', hσ⟩
      have hfσ : (f σm : G) • σ = (g : G) • (g' • σ) := by
        rw [hg', ← mul_smul, mul_inv_cancel_left]
      rw [hfσ, hfix σ hσ', hg σ hσ']

/-- **Proposition III.1.1, second part** (Bredon, p. 116): if the action on `K` satisfies (A),
the action on the barycentric subdivision satisfies (B) for every subgroup. -/
theorem conditionB_barycentricSubdivision [K.IsSimplicialAction G] (hA : ConditionA K G)
    (H : Subgroup G) :
    letI := faceMulAction K G
    ConditionB K.barycentricSubdivision H := by
  let _ := faceMulAction K G
  intro ρ hρ τ hτ f hf
  exact conditionB_barycentricSubdivision_aux hA H ρ.card ρ rfl hρ τ hτ f hf

/-- If the action on `K` satisfies (A), the action on the barycentric subdivision is regular. -/
theorem isRegularAction_barycentricSubdivision [K.IsSimplicialAction G] (hA : ConditionA K G) :
    letI := faceMulAction K G
    IsRegularAction K.barycentricSubdivision G := by
  let _ := faceMulAction K G
  have : K.barycentricSubdivision.IsSimplicialAction G :=
    IsSimplicialAction.barycentricSubdivision
  exact ⟨conditionB_barycentricSubdivision hA⟩

/-- **Every simplicial action becomes regular on the second barycentric subdivision**
(Bredon, p. 117). -/
theorem isRegularAction_sd_sd [K.IsSimplicialAction G] :
    letI := faceMulAction K G
    haveI : K.barycentricSubdivision.IsSimplicialAction G :=
      IsSimplicialAction.barycentricSubdivision
    letI := faceMulAction K.barycentricSubdivision G
    IsRegularAction K.barycentricSubdivision.barycentricSubdivision G := by
  let _ := faceMulAction K G
  have : K.barycentricSubdivision.IsSimplicialAction G :=
    IsSimplicialAction.barycentricSubdivision
  let _ := faceMulAction K.barycentricSubdivision G
  exact isRegularAction_barycentricSubdivision conditionA_barycentricSubdivision

end Subdivision

section Subcomplexes

variable {G : Type*} [Group G] [MulAction G V]

/-- A subcomplex `L` is *invariant* under `G` if every `g` sends faces of `L` to faces of `L`. -/
class IsInvariant (L : PreAbstractSimplicialComplex V) (G : Type*) [Group G] [MulAction G V] :
    Prop where
  /-- Translates of faces of `L` are faces of `L`. -/
  smul_mem : ∀ (g : G) ⦃s : Finset V⦄, s ∈ L → s.map ⟨(g • ·), MulAction.injective g⟩ ∈ L

/-- The empty subcomplex is invariant. -/
instance IsInvariant.bot : IsInvariant (⊥ : PreAbstractSimplicialComplex V) G :=
  ⟨fun _ _ h => h.elim⟩

/-- A simplicial `G`-complex is an invariant subcomplex of itself. -/
instance IsInvariant.self (K : AbstractSimplicialComplex V) [K.IsSimplicialAction G] :
    IsInvariant K.toPreAbstractSimplicialComplex G :=
  ⟨fun g _ hs => IsSimplicialAction.smul_mem (K := K) g hs⟩

/-- Membership of a translate in an invariant subcomplex. -/
theorem IsInvariant.map_smul_mem_iff (L : PreAbstractSimplicialComplex V) [IsInvariant L G]
    (g : G) (s : Finset V) : s.map ⟨(g • ·), MulAction.injective g⟩ ∈ L ↔ s ∈ L := by
  refine ⟨fun h => ?_, fun h => IsInvariant.smul_mem g h⟩
  have h' := IsInvariant.smul_mem (L := L) g⁻¹ h
  have he : (⟨(g • ·), MulAction.injective g⟩ : V ↪ V).trans
      ⟨(g⁻¹ • ·), MulAction.injective g⁻¹⟩ = Function.Embedding.refl V :=
    Function.Embedding.ext fun v => inv_smul_smul g v
  rwa [Finset.map_map, he, Finset.map_refl] at h'

variable (G)

/-- The fixed complex `K^G` (Bredon, p. 117): the complex on the fixed vertices whose faces are
the faces of `K` fixed pointwise by `G`. -/
abbrev fixedComplex (K : AbstractSimplicialComplex V) :
    AbstractSimplicialComplex (MulAction.fixedPoints G V) :=
  K.restrict (MulAction.fixedPoints G V)

/-- The relative fixed subcomplex `L^G` of a subcomplex, on the fixed vertices. -/
def preFixedComplex (L : PreAbstractSimplicialComplex V) :
    PreAbstractSimplicialComplex (MulAction.fixedPoints G V) :=
  L.restrict (MulAction.fixedPoints G V)

/-- The faces of a subcomplex fixed pointwise by `G`, as a subcomplex on `V`. -/
def fixedSubcomplex (L : PreAbstractSimplicialComplex V) : PreAbstractSimplicialComplex V where
  faces := {s | s ∈ L ∧ ∀ v ∈ s, ∀ g : G, g • v = v}
  isRelLowerSet_faces := fun {_} hs =>
    ⟨(L.isRelLowerSet_faces hs.1).1, fun {_} hts ht =>
      ⟨(L.isRelLowerSet_faces hs.1).2 hts ht, fun v hv => hs.2 v (hts hv)⟩⟩

/-- The image `L/G` of a subcomplex in the orbit space: the images of the faces of `L` under the
orbit map (Bredon, p. 117). For `L = K` this is `K.quotient G`. -/
def preQuotient (L : PreAbstractSimplicialComplex V) :
    PreAbstractSimplicialComplex (MulAction.orbitRel.Quotient G V) where
  faces := {s | ∃ σ ∈ L, Quotient.mk (MulAction.orbitRel G V) '' (σ : Set V) = (s : Set _)}
  isRelLowerSet_faces := by
    classical
    rintro s ⟨σ, hσ, hs⟩
    refine ⟨Finset.coe_nonempty.mp (hs ▸ Set.Nonempty.image _ (L.isRelLowerSet_faces hσ).1),
      fun {t} hts ht => ?_⟩
    let τ := σ.filter (fun v => orbitQuotMk G v ∈ t)
    have hτ_ne : τ.Nonempty := by
      obtain ⟨q, hqt⟩ := ht
      obtain ⟨v, hv, hqv⟩ := hs ▸ Finset.mem_coe.mpr (hts hqt)
      exact ⟨v, Finset.mem_filter.mpr ⟨hv, by change Quotient.mk _ v ∈ t; rw [hqv]; exact hqt⟩⟩
    refine ⟨τ, L.isRelLowerSet_faces.mem_of_le hσ (Finset.filter_subset _ _) hτ_ne, ?_⟩
    ext q
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, τ, orbitQuotMk]
    refine ⟨fun ⟨v, ⟨_, hvt⟩, hqv⟩ => hqv ▸ hvt, fun hqt => ?_⟩
    obtain ⟨v, hv, hqv⟩ := hs ▸ Finset.mem_coe.mpr (hts hqt)
    exact ⟨v, ⟨hv, hqv ▸ hqt⟩, hqv⟩

variable {G}

/-- Faces of `K^G` are the faces of `K` whose vertices are fixed. -/
@[simp]
theorem mem_fixedComplex_iff (K : AbstractSimplicialComplex V)
    (s : Finset (MulAction.fixedPoints G V)) :
    s ∈ fixedComplex G K ↔ s.map (Function.Embedding.subtype _) ∈ K := by
  rw [fixedComplex, ← AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.restrict_toPreAbstractSimplicialComplex,
    PreAbstractSimplicialComplex.mem_restrict_iff_map]
  rfl

/-- Faces of `L/G` are the images of faces of `L`. -/
theorem mem_preQuotient_iff {L : PreAbstractSimplicialComplex V}
    {s : Finset (MulAction.orbitRel.Quotient G V)} :
    s ∈ preQuotient G L ↔
      ∃ σ ∈ L, Quotient.mk (MulAction.orbitRel G V) '' (σ : Set V) = (s : Set _) :=
  Iff.rfl

/-- `L/G` for `L = K` has the faces of `K/G`. -/
theorem preQuotient_self (K : AbstractSimplicialComplex V) :
    preQuotient G K.toPreAbstractSimplicialComplex =
      (K.quotient G).toPreAbstractSimplicialComplex :=
  rfl

/-- `L/G` is monotone in `L`. -/
theorem preQuotient_mono {L L' : PreAbstractSimplicialComplex V} (h : L ≤ L') :
    preQuotient G L ≤ preQuotient G L' := fun _ ⟨σ, hσ, hs⟩ => ⟨σ, h hσ, hs⟩

/-- `L^G` is monotone in `L`. -/
theorem fixedSubcomplex_le (L : PreAbstractSimplicialComplex V) : fixedSubcomplex G L ≤ L :=
  fun _ hs => hs.1

/-- For a regular action and an invariant subcomplex `L ≤ K`, a face of `K` lies over a face of
`L/G` only if it is a face of `L`: the faces over a face of `K/G` form one orbit. -/
theorem image_mem_preQuotient_iff [DecidableEq V] [DecidableEq (MulAction.orbitRel.Quotient G V)]
    {K : AbstractSimplicialComplex V} [IsRegularAction K G] {L : PreAbstractSimplicialComplex V}
    [IsInvariant L G] (hLK : L ≤ K.toPreAbstractSimplicialComplex) {s : Finset V} (hs : s ∈ K) :
    s.image (orbitQuotMk G) ∈ preQuotient G L ↔ s ∈ L := by
  constructor
  · rintro ⟨σ, hσ, hσs⟩
    have hσs' : σ.image (orbitQuotMk G) = s.image (orbitQuotMk G) := by
      rw [← Finset.coe_inj, Finset.coe_image]; exact hσs
    obtain ⟨g, hg⟩ := (IsRegularAction.conditionB (K := K) (G := G) ⊤).exists_smul_eq_of_image_eq
      (hLK hσ) hs hσs'
    rw [← hg]
    simpa [Finset.map_eq_image] using IsInvariant.smul_mem (L := L) g hσ
  · intro h
    exact ⟨s, h, by rw [Finset.coe_image]⟩

end Subcomplexes

end TopComb.Smith
