module

public import TopComb.Cech.QuaternionThomFibre
public import TopComb.Cech.ThomClass

/-!
# The Thom isomorphism of bundles of fibre pairs

Let `p : E → Z` be a map with fibre pair `(D, S₀)`: there are a space `P`, a surjective map
`q : P → Z` and a map `P × D → E`, `(x, z) ↦ φ_x(z)`, with `p(φ_x(z)) = q(x)` and
`φ_x(z) ∈ S ⟺ z ∈ S₀` for a closed set `S ⊆ E` (`Cech.EvenThom.IsFibreBundle`). In the application
`P` is a free `G`-space, `Z = P/G`, `D` the cone over the compact group `G` with base `S₀ = G`, and
`E = P ×_G D` the mapping cylinder of the orbit map.

Let `V` be a Thom class of `(D, S₀)` of even degree `d > 0` (`Cech.EvenThom.IsThomFibre`) which is
preserved by the changes of the maps `φ_x` in a fibre (`Cech.EvenThom.IsFibreInvariant`). A class
`u ∈ Ȟᵈ(E, S; R)` is a **Thom class** if `φ_x^* u = V` for every `x ∈ P`
(`Cech.EvenThom.IsBundleClass`). If `Z` is the union of finitely many closed sets with
trivializations (`Cech.EvenThom.HasTrivialization`), then

* `Cech.EvenThom.IsBundleClass.isThom`: the **Thom isomorphism**
  `Ȟⁱ(Z, K; M) ≅ Ȟᵈ⁺ⁱ(E, S ∪ p⁻¹K; M)`, `a ↦ u ∪ p^*a`, for every closed `K ⊆ Z`;
* `Cech.EvenThom.IsBundleClass.unique`: a Thom class is unique;
* `Cech.EvenThom.exists_isBundleClass`: a Thom class exists.

Compare Bredon, *Introduction to Compact Transformation Groups*, p. 161, where the Thom isomorphism
is used for the `2`-disk bundles of free circle actions; the version of this file is used for the
`4`-disk bundles of the free actions of the unit quaternions in Exercise III.12 (p. 169).

**Proof.** Over a closed set with a trivialization a class is determined by its restrictions to the
fibres (`Cech.EvenThom.IsThomFibre.eq_prodClass`), so the classes over the members of the covering
agree on the intersections and are glued by the closed Mayer–Vietoris sequence. The Thom
isomorphism passes from `F ∪ K` to `K` for a closed set `F` with a trivialization, and holds for
`K = Z`. The uniqueness follows from the Thom isomorphism.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology

namespace TopComb.Cech.EvenThom

universe u v

section Defs

variable {E Z P : Type u} [TopologicalSpace E] [TopologicalSpace Z] [TopologicalSpace P]
  {D : Type} [TopologicalSpace D] (p : E → Z) (S : Set E) (φ : P → D → E) (q : P → Z)
  (S₀ : Set D)

/-- **A bundle of fibre pairs `(D, S₀)`**: the maps `φ_x : D → E`, `x ∈ P`, onto the fibres of
`p : E → Z` over the points `q(x)`, with `φ_x⁻¹(S) = S₀`. -/
structure IsFibreBundle : Prop where
  continuous_proj : Continuous p
  isClosed : IsClosed S
  continuous_fibre : Continuous fun x : P × D => φ x.1 x.2
  proj_fibre : ∀ x z, p (φ x z) = q x
  mem_iff : ∀ x z, φ x z ∈ S ↔ z ∈ S₀
  surjective : Function.Surjective q

/-- **Trivializations over `F ⊆ Z`**: a section `s : F → P` of `q` for which
`F × D → E`, `(c, z) ↦ φ_{s(c)}(z)`, is a closed embedding onto `p⁻¹F`. -/
def HasTrivialization (F : Set Z) : Prop :=
  ∃ s : F → P, Continuous s ∧ (∀ c, q (s c) = c) ∧
    IsClosedEmbedding (fun x : F × D => φ (s x.1) x.2) ∧
      p ⁻¹' F ⊆ range (fun x : F × D => φ (s x.1) x.2)

variable {p φ q} in
/-- Trivializations restrict to closed subsets. -/
theorem HasTrivialization.mono {F F' : Set Z} (h : HasTrivialization p φ q F) (hF' : IsClosed F')
    (hF : F' ⊆ F) (hp : ∀ x z, p (φ x z) = q x) : HasTrivialization p φ q F' := by
  obtain ⟨s, hs, hqs, he, hr⟩ := h
  have hi : IsClosedEmbedding (inclusion hF) := by
    refine ⟨(IsEmbedding.inclusion hF), ?_⟩
    rw [range_inclusion]
    exact hF'.preimage continuous_subtype_val
  refine ⟨s ∘ inclusion hF, hs.comp hi.continuous, fun c => hqs _,
    he.comp (hi.prodMap IsClosedEmbedding.id), fun x hx => ?_⟩
  obtain ⟨⟨c, z⟩, rfl⟩ := hr (hF hx)
  have hc : (c : Z) ∈ F' := by
    rw [mem_preimage, hp, hqs] at hx
    exact hx
  exact ⟨(⟨c, hc⟩, z), rfl⟩

variable {S₀} {R : Type v} [CommRing R] {d : ℕ}
  (V : cohomology PUnit.{1} (PUnit.{u + 1} × D) (Prod.snd ⁻¹' S₀) (Smith.fieldCoeff.{v, u} R) d)

/-- **The class `V` is preserved by the changes of the maps `φ_x`**: for `q(x) = q(x')` the maps
`φ_x`, `φ_{x'}` differ by a map `α` of `(D, S₀)` with `α^*V = V`. -/
def IsFibreInvariant : Prop :=
  ∀ x x', q x = q x' → ∃ (α : D → D) (hα : Continuous α) (hS : S₀ ⊆ α ⁻¹' S₀),
    (∀ z, φ x' z = φ x (α z)) ∧
      (cohomologyMap .rel _ d (continuous_id.prodMap hα) (punit_equivariant _)
        (snd_preimage_subset hS)).hom V = V

/-- The map `pt × D → E` of `φ_x`. -/
abbrev fibreMap (x : P) (y : PUnit.{u + 1} × D) : E :=
  φ x y.2

variable {p S φ q}

theorem IsFibreBundle.continuous_fibreMap (h : IsFibreBundle p S φ q S₀) (x : P) :
    Continuous (fibreMap φ x) :=
  h.continuous_fibre.comp (by fun_prop : Continuous fun y : PUnit.{u + 1} × D => (x, y.2))

theorem IsFibreBundle.fibreMap_subset (h : IsFibreBundle p S φ q S₀) (x : P) :
    Prod.snd ⁻¹' S₀ ⊆ fibreMap φ x ⁻¹' S :=
  fun y hy => (h.mem_iff x y.2).2 hy

/-- **Thom classes of a bundle of fibre pairs**: classes `u ∈ Ȟᵈ(E, S; R)` with `φ_x^*u = V` for
every `x ∈ P`. -/
def IsBundleClass (h : IsFibreBundle p S φ q S₀)
    (u : cohomology PUnit.{1} E S (Smith.fieldCoeff.{v, u} R) d) : Prop :=
  ∀ x, (cohomologyMap .rel _ d (h.continuous_fibreMap x) (punit_equivariant _)
    (h.fibreMap_subset x)).hom u = V

end Defs

section Thom

variable {E Z P : Type u} [TopologicalSpace E] [TopologicalSpace Z] [TopologicalSpace P]
  {D : Type} [TopologicalSpace D] {p : E → Z} {S : Set E} {φ : P → D → E} {q : P → Z}
  {S₀ : Set D} {R : Type v} [CommRing R] {d : ℕ}
  {V : cohomology PUnit.{1} (PUnit.{u + 1} × D) (Prod.snd ⁻¹' S₀) (Smith.fieldCoeff.{v, u} R) d}
  (h : IsFibreBundle p S φ q S₀)

/-- The chart `F × D → E` of a map `s : F → P`. -/
abbrev bundleChart {C : Type u} (φ : P → D → E) (s : C → P) : C × D → E :=
  fun x => φ (s x.1) x.2

include h in
theorem IsFibreBundle.continuous_bundleChart {C : Type u} [TopologicalSpace C] {s : C → P}
    (hs : Continuous s) : Continuous (bundleChart φ s) :=
  h.continuous_fibre.comp (hs.prodMap continuous_id)

include h in
theorem IsFibreBundle.bundleChart_preimage {C : Type u} (s : C → P) :
    bundleChart φ s ⁻¹' S = Prod.snd ⁻¹' S₀ :=
  Set.ext fun _ => h.mem_iff _ _

/-- **Thom classes pull back to the product classes under charts.** -/
theorem IsBundleClass.cohomologyMap_bundleChart
    {u : cohomology PUnit.{1} E S (Smith.fieldCoeff.{v, u} R) d} (hu : IsBundleClass V h u)
    (hV : IsThomFibre V) {C : Type u} [TopologicalSpace C] [ParacompactSpace C] [T2Space C]
    {s : C → P} (hs : Continuous s) :
    (cohomologyMap .rel _ d (h.continuous_bundleChart hs) (punit_equivariant _)
      (h.bundleChart_preimage s).ge).hom u = prodClass V C := by
  refine hV.eq_prodClass _ fun c => ?_
  exact (cohomologyMap_cohomologyMap_apply _ d (continuous_fibreIncl c)
    (h.continuous_bundleChart hs) (h.continuous_fibreMap (s c)) (fun _ => rfl)
    (fibreIncl_subset S₀ c) (h.bundleChart_preimage s).ge (h.fibreMap_subset (s c)) u).trans
    (hu (s c))

variable [ParacompactSpace E] [T2Space E] [ParacompactSpace Z] [T2Space Z] (hd : Even d)
  (hd0 : 0 < d)

include hd hd0 in
/-- **The Thom property passes from `F ∪ K` to `K`** for closed `F, K ⊆ Z`, `F` with a
trivialization. -/
theorem IsBundleClass.isThom_of_union
    {u : cohomology PUnit.{1} E S (Smith.fieldCoeff.{v, u} R) d} (hu : IsBundleClass V h u)
    (hV : IsThomFibre V) {K F : Set Z} (hK : IsClosed K) (hF : IsClosed F)
    (hsec : HasTrivialization p φ q F) (hFK : IsThom h.continuous_proj u (F ∪ K)) :
    IsThom h.continuous_proj u K := by
  have := hF.isClosedEmbedding_subtypeVal.paracompactSpace
  obtain ⟨s, hsc, hs, he, hr⟩ := hsec
  refine IsThom.of_isThomIn_left h.continuous_proj h.isClosed hd hd0 u
    (hF.union hK) hK subset_union_right hFK ?_
  exact IsThomIn.of_isThom h.continuous_proj h.isClosed u (hF.union hK) hK
    subset_union_right (hV F _ (hK.preimage continuous_subtype_val))
    hF.isClosedEmbedding_subtypeVal he
    (fun x => (h.proj_fibre _ _).trans (hs _)) (by rw [Subtype.range_coe]; exact subset_union_left)
    (by rw [Subtype.range_coe]) rfl
    (by
      rw [Subtype.range_coe]
      refine Subset.antisymm ?_ hr
      rintro _ ⟨x, rfl⟩
      change p (φ _ _) ∈ F
      rw [h.proj_fibre, hs]
      exact x.1.2)
    (h.bundleChart_preimage s) (hu.cohomologyMap_bundleChart h hV hsc)

variable {N : ℕ} {F : Fin N → Set Z} (hF : ∀ k, IsClosed (F k)) (hcov : ⋃ k, F k = univ)
  (hsec : ∀ k, HasTrivialization p φ q (F k))

include hd hd0 hF hcov hsec in
/-- **The Thom isomorphism of a bundle of fibre pairs**: for a Thom class `u` and every closed
`K ⊆ Z` the maps `Ȟⁱ(Z, K; M) → Ȟᵈ⁺ⁱ(E, S ∪ p⁻¹K; M)`, `a ↦ u ∪ p^*a`, are bijective, and the
groups of `(E, S ∪ p⁻¹K)` of degrees `< d` vanish. -/
theorem IsBundleClass.isThom
    {u : cohomology PUnit.{1} E S (Smith.fieldCoeff.{v, u} R) d} (hu : IsBundleClass V h u)
    (hV : IsThomFibre V) {K : Set Z} (hK : IsClosed K) : IsThom h.continuous_proj u K := by
  have key : ∀ t : Finset (Fin N), ∀ K : Set Z, IsClosed K →
      IsThom h.continuous_proj u (K ∪ ⋃ k ∈ t, F k) → IsThom h.continuous_proj u K := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro K _ h
      simpa using h
    | insert a t _ ih =>
      intro K hK h'
      rw [Finset.set_biUnion_insert, ← union_assoc] at h'
      have h'' := ih _ (hK.union (hF a)) h'
      rw [union_comm] at h''
      exact hu.isThom_of_union h hd hd0 hV hK (hF a) (hsec a) h''
  refine key Finset.univ K hK ?_
  rw [show K ∪ ⋃ k ∈ (Finset.univ : Finset (Fin N)), F k = univ by simp [hcov]]
  exact isThom_univ _ u

omit [ParacompactSpace E] [T2Space E] [ParacompactSpace Z] [T2Space Z] in
/-- The restriction of `u ∪ p^*a`, `a ∈ Ȟ⁰(Z)`, to the fibre of `x` is `V ∪ pr^*(a|q(x))`. -/
theorem IsBundleClass.cohomologyMap_cup {u : cohomology PUnit.{1} E S (Smith.fieldCoeff.{v, u} R) d}
    (hu : IsBundleClass V h u) (x : P)
    (hs : (Prod.snd ⁻¹' S₀ ∪ Prod.fst ⁻¹' ∅ : Set (PUnit.{u + 1} × D)) ⊆
      fibreMap φ x ⁻¹' (S ∪ p ⁻¹' ∅)) {M : ModuleCat.{max u v} R}
    (a : cohomology PUnit.{1} Z ∅ M 0) :
    (cohomologyMap .rel M d (h.continuous_fibreMap x) (punit_equivariant _) hs).hom
      (cup (Smith.smulPairing R M) subset_rfl (add_zero d) u
        ((cohomologyMap .rel M 0 h.continuous_proj (punit_equivariant _)
          (subset_rfl : p ⁻¹' ∅ ⊆ _)).hom a)) =
      cup (Smith.smulPairing R M) subset_rfl (add_zero d) V
        ((cohomologyMap .rel M 0 continuous_fst (punit_equivariant _)
          (subset_rfl : Prod.fst ⁻¹' ∅ ⊆ _)).hom ((pointRestrict M (q x)).hom a)) := by
  refine (Cech.cohomologyMap_cup (h.continuous_fibreMap x) (punit_equivariant _)
    (Smith.smulPairing R M) subset_rfl subset_rfl (h.fibreMap_subset x)
    (B' := Prod.fst ⁻¹' ∅) (empty_subset _) hs (add_zero d) _ _).trans ?_
  rw [hu x]
  refine congrArg (cup (Smith.smulPairing R M) subset_rfl (add_zero d) _) ?_
  have hf : Continuous fun _ : PUnit.{u + 1} × D => q x := continuous_const
  exact (cohomologyMap_cohomologyMap_apply M 0 (h.continuous_fibreMap x) h.continuous_proj hf
    (fun y => h.proj_fibre x y.2) _ _ (empty_subset _) a).trans
    (cohomologyMap_cohomologyMap_apply M 0 continuous_fst continuous_const hf
    (fun _ => rfl) _ _ (empty_subset _) a).symm

include hd hd0 hF hcov hsec in
/-- **Uniqueness of the Thom class of a bundle of fibre pairs.** -/
theorem IsBundleClass.unique
    {u w : cohomology PUnit.{1} E S (Smith.fieldCoeff.{v, u} R) d} (hu : IsBundleClass V h u)
    (hw : IsBundleClass V h w) (hV : IsThomFibre V) : w = u := by
  have hE : S ∪ p ⁻¹' ∅ = S := by rw [preimage_empty, union_empty]
  have hE' : (Prod.snd ⁻¹' S₀ ∪ Prod.fst ⁻¹' ∅ : Set (PUnit.{u + 1} × D)) = Prod.snd ⁻¹' S₀ := by
    rw [preimage_empty, union_empty]
  have t := ((isThom_iff h.continuous_proj u).1 (hu.isThom h hd hd0 hF hcov hsec hV isClosed_empty)
    (Smith.fieldCoeff.{v, u} R)).1 0 d (add_zero d)
  obtain ⟨a, ha⟩ := t.2 ((cohomologyMapOfSubset PUnit.{1} .rel hE.le _ d).hom (w - u))
  suffices ha0 : a = 0 by
    rw [ha0] at ha
    dsimp only at ha
    rw [map_zero, map_zero] at ha
    exact sub_eq_zero.1 ((bijective_cohomologyMapOfSubset_of_eq (Smith.fieldCoeff.{v, u} R) d
      hE.le hE.symm).1 (by rw [← ha, map_zero]))
  refine eq_zero_of_points _ a fun c => ?_
  obtain ⟨x, rfl⟩ := h.surjective c
  have tc := ((isThom_iff continuous_fst _).1 (hV PUnit.{u + 1} ∅ isClosed_empty)
    (Smith.fieldCoeff.{v, u} R)).1 0 d (add_zero d)
  have hs : (Prod.snd ⁻¹' S₀ ∪ Prod.fst ⁻¹' ∅ : Set (PUnit.{u + 1} × D)) ⊆
      fibreMap φ x ⁻¹' (S ∪ p ⁻¹' ∅) := by
    rw [hE, hE']
    exact h.fibreMap_subset x
  have hc := (hu.cohomologyMap_cup h x hs a).symm.trans ((congrArg
    (cohomologyMap .rel (Smith.fieldCoeff.{v, u} R) d (h.continuous_fibreMap x)
      (punit_equivariant _) hs).hom ha).trans
    (cohomologyMap_restrict_apply (h.continuous_fibreMap x) (h.fibreMap_subset x) hs
      hE'.le hE.le (w - u)))
  rw [map_sub, hw x, hu x, sub_self, map_zero] at hc
  rw [prodClass_punit] at tc
  refine tc.1 (hc.trans ?_)
  dsimp only
  rw [map_zero, map_zero]

end Thom

section Existence

variable {E Z P : Type u} [TopologicalSpace E] [TopologicalSpace Z] [TopologicalSpace P]
  {D : Type} [TopologicalSpace D] {p : E → Z} {S : Set E} {φ : P → D → E} {q : P → Z}
  {S₀ : Set D} {R : Type v} [CommRing R] {d : ℕ}
  {V : cohomology PUnit.{1} (PUnit.{u + 1} × D) (Prod.snd ⁻¹' S₀) (Smith.fieldCoeff.{v, u} R) d}
  (h : IsFibreBundle p S φ q S₀)

/-- The map of a chart over `G ⊆ Z` on the classes of `(p⁻¹G, S ∩ p⁻¹G)`. -/
abbrev chartMapOver {C : Type u} [TopologicalSpace C] (M : ModuleCat.{max u v} R) (n : ℕ)
    {s : C → P} (hs : Continuous s) {G : Set Z} (hG : ∀ c, q (s c) ∈ G) :
    cohomologyIn PUnit.{1} E (inter_subset_left : p ⁻¹' G ∩ S ⊆ p ⁻¹' G) M n ⟶
      cohomologyIn PUnit.{1} (C × D) (subset_univ (Prod.snd ⁻¹' S₀)) M n :=
  cohomologyInMap .rel M n (h.continuous_bundleChart hs) (punit_equivariant _)
    (subset_univ _) inter_subset_left
    (fun x _ => (congrArg (· ∈ G) (h.proj_fibre (s x.1) x.2)).mpr (hG x.1))
    (fun x hx => ⟨(congrArg (· ∈ G) (h.proj_fibre (s x.1) x.2)).mpr (hG x.1),
      (h.mem_iff _ _).2 hx⟩)

variable (V) in
/-- **Thom classes over `G ⊆ Z`**: classes of `(p⁻¹G, S ∩ p⁻¹G)` in `E` whose restriction to every
fibre over `G` is `V`. -/
def IsBundleClassOver (G : Set Z) (y : cohomologyIn PUnit.{1} E
    (inter_subset_left : p ⁻¹' G ∩ S ⊆ p ⁻¹' G) (Smith.fieldCoeff.{v, u} R) d) : Prop :=
  ∀ (x : P) (hx : q x ∈ G), (chartMapOver h _ d (s := fun _ : PUnit.{u + 1} => x)
    continuous_const (fun _ => hx)).hom y =
      (cohomologyToIn PUnit.{1} .rel (subset_univ (Prod.snd ⁻¹' S₀)) _ d).hom V

/-- Charts over `G' ⊆ G` and the restriction from `G` to `G'`. -/
theorem chartMapOver_pairRestrict {C : Type u} [TopologicalSpace C] (M : ModuleCat.{max u v} R)
    (n : ℕ) {s : C → P} (hs : Continuous s) {G G' : Set Z} (hGG : G' ⊆ G)
    (hG' : ∀ c, q (s c) ∈ G') (y : cohomologyIn PUnit.{1} E
      (inter_subset_left : p ⁻¹' G ∩ S ⊆ p ⁻¹' G) M n) :
    (chartMapOver h M n hs hG').hom ((pairRestrict M S n (preimage_mono hGG)).hom y) =
      (chartMapOver h M n hs (fun c => hGG (hG' c))).hom y :=
  cohomologyInMap_cohomologyInMap_apply M n (A' := p ⁻¹' G') (B' := p ⁻¹' G' ∩ S)
    (A'' := p ⁻¹' G) (B'' := p ⁻¹' G ∩ S) (h.continuous_bundleChart hs) continuous_id
    (h.continuous_bundleChart hs) (fun _ => rfl) _ _ _ _ _ _ _ _ _ y

/-- Restrictions of Thom classes over `G` are Thom classes over `G' ⊆ G`. -/
theorem IsBundleClassOver.pairRestrict {G G' : Set Z} (hGG : G' ⊆ G)
    {y : cohomologyIn PUnit.{1} E (inter_subset_left : p ⁻¹' G ∩ S ⊆ p ⁻¹' G)
      (Smith.fieldCoeff.{v, u} R) d} (hy : IsBundleClassOver V h G y) :
    IsBundleClassOver V h G' ((Cech.pairRestrict _ S d (preimage_mono hGG)).hom y) :=
  fun x hx => (chartMapOver_pairRestrict h _ d continuous_const hGG (fun _ => hx) y).trans
    (hy x (hGG hx))

/-- The restriction of a chart to the fibre over `c`. -/
theorem fibreIncl_chartMapOver {C : Type u} [TopologicalSpace C] (M : ModuleCat.{max u v} R)
    (n : ℕ) {s : C → P} (hs : Continuous s) {G : Set Z} (hG : ∀ c, q (s c) ∈ G) (c : C)
    (y : cohomologyIn PUnit.{1} E (inter_subset_left : p ⁻¹' G ∩ S ⊆ p ⁻¹' G) M n) :
    (cohomologyInMap .rel M n (continuous_fibreIncl c) (punit_equivariant _)
      (subset_univ (Prod.snd ⁻¹' S₀)) (subset_univ (Prod.snd ⁻¹' S₀)) preimage_univ.ge
      (fibreIncl_subset S₀ c)).hom ((chartMapOver h M n hs hG).hom y) =
      (chartMapOver h M n (s := fun _ : PUnit.{u + 1} => s c) continuous_const
        (fun _ => hG c)).hom y :=
  cohomologyInMap_cohomologyInMap_apply M n (A' := univ) (B' := Prod.snd ⁻¹' S₀)
    (A'' := p ⁻¹' G) (B'' := p ⁻¹' G ∩ S) (continuous_fibreIncl c)
    (h.continuous_bundleChart hs) _ (fun _ => rfl) _ _ _ _ _ _ _ _ _ y

/-- **Charts pull Thom classes over `G` back to the product class.** -/
theorem IsBundleClassOver.chartMapOver (hV : IsThomFibre V) {C : Type u} [TopologicalSpace C]
    [ParacompactSpace C] [T2Space C] {s : C → P} (hs : Continuous s) {G : Set Z}
    (hG : ∀ c, q (s c) ∈ G) {y : cohomologyIn PUnit.{1} E
      (inter_subset_left : p ⁻¹' G ∩ S ⊆ p ⁻¹' G) (Smith.fieldCoeff.{v, u} R) d}
    (hy : IsBundleClassOver V h G y) :
    (EvenThom.chartMapOver h _ d hs hG).hom y =
      (cohomologyToIn PUnit.{1} .rel (subset_univ (Prod.snd ⁻¹' S₀)) _ d).hom
        (prodClass V C) := by
  obtain ⟨w, hw⟩ := (bijective_cohomologyToIn_univ _ d (Prod.snd ⁻¹' S₀ : Set (C × D))).2
    ((EvenThom.chartMapOver h _ d hs hG).hom y)
  rw [← hw]
  congr 1
  refine hV.eq_prodClass w fun c => ?_
  apply (bijective_cohomologyToIn_univ _ d (Prod.snd ⁻¹' S₀ : Set (PUnit.{u + 1} × D))).1
  rw [← cohomologyInMap_cohomologyToIn' _ d (continuous_fibreIncl c) preimage_univ.ge
    (fibreIncl_subset S₀ c) w, hw, fibreIncl_chartMapOver, hy (s c) (hG c)]

variable [T2Space Z] [ParacompactSpace Z]

section Local

variable {F : Set Z}

omit [T2Space Z] [ParacompactSpace Z] in
/-- **The chart of a trivialization over `F`** is bijective on the classes of `(p⁻¹F, S ∩ p⁻¹F)`. -/
theorem bijective_chartMapOver [T2Space E] (M : ModuleCat.{max u v} R) (n : ℕ) {s : F → P}
    (hsc : Continuous s) (hs : ∀ c, q (s c) ∈ F)
    (he : IsClosedEmbedding (fun x : F × D => φ (s x.1) x.2))
    (hr : p ⁻¹' F ⊆ range (fun x : F × D => φ (s x.1) x.2)) :
    Function.Bijective (chartMapOver h M n hsc hs).hom := by
  have hmem : ∀ x : F × D, φ (s x.1) x.2 ∈ p ⁻¹' F := fun x => by
    rw [mem_preimage, h.proj_fibre]
    exact hs x.1
  refine bijective_cohomologyInMap_of_isClosedEmbedding M n he
    (Subset.antisymm (range_subset_iff.2 hmem) hr) inter_subset_left ?_
  rw [preimage_inter, h.bundleChart_preimage s]
  exact inter_eq_right.2 fun x _ => hmem x

variable (hF : IsClosed F)

include hF in
/-- **Thom classes over a closed set with a trivialization are unique.** -/
theorem IsBundleClassOver.eq_of_trivialization [T2Space E] (hV : IsThomFibre V)
    (hsec : HasTrivialization p φ q F) {y y' : cohomologyIn PUnit.{1} E
      (inter_subset_left : p ⁻¹' F ∩ S ⊆ p ⁻¹' F) (Smith.fieldCoeff.{v, u} R) d}
    (hy : IsBundleClassOver V h F y) (hy' : IsBundleClassOver V h F y') : y = y' := by
  have := hF.isClosedEmbedding_subtypeVal.paracompactSpace
  obtain ⟨s, hsc, hs, he, hr⟩ := hsec
  have hsF : ∀ c, q (s c) ∈ F := fun c => (hs c).symm ▸ c.2
  exact (bijective_chartMapOver h _ d hsc hsF he hr).1
    ((hy.chartMapOver h hV hsc hsF).trans (hy'.chartMapOver h hV hsc hsF).symm)

omit [T2Space Z] in
include hF in
/-- **Thom classes over a closed set with a trivialization exist.** -/
theorem exists_isBundleClassOver [T2Space E] (hinv : IsFibreInvariant φ q V)
    (hsec : HasTrivialization p φ q F) : ∃ y : cohomologyIn PUnit.{1} E
      (inter_subset_left : p ⁻¹' F ∩ S ⊆ p ⁻¹' F) (Smith.fieldCoeff.{v, u} R) d,
      IsBundleClassOver V h F y := by
  have := hF.isClosedEmbedding_subtypeVal.paracompactSpace
  obtain ⟨s, hsc, hs, he, hr⟩ := hsec
  have hsF : ∀ c, q (s c) ∈ F := fun c => (hs c).symm ▸ c.2
  obtain ⟨y, hy⟩ := (bijective_chartMapOver h (Smith.fieldCoeff.{v, u} R) d hsc hsF he hr).2
    ((cohomologyToIn PUnit.{1} .rel (subset_univ (Prod.snd ⁻¹' S₀)) _ d).hom (prodClass V F))
  refine ⟨y, fun x hx => ?_⟩
  obtain ⟨α, hα, hS, hαφ, hαV⟩ := hinv (s ⟨q x, hx⟩) x (hs ⟨q x, hx⟩)
  -- the fibre of `s (q x)`
  have h₁ : (chartMapOver h _ d (s := fun _ : PUnit.{u + 1} => s ⟨q x, hx⟩) continuous_const
      (fun _ => hsF ⟨q x, hx⟩)).hom y =
      (cohomologyToIn PUnit.{1} .rel (subset_univ (Prod.snd ⁻¹' S₀)) _ d).hom V := by
    rw [← fibreIncl_chartMapOver h _ d hsc hsF ⟨q x, hx⟩ y, hy, cohomologyInMap_cohomologyToIn',
      cohomologyMap_prodClass V (f := fun _ : PUnit.{u + 1} => (⟨q x, hx⟩ : F)) continuous_const,
      prodClass_punit]
  -- the fibre of `x`
  rw [← hαV, ← cohomologyInMap_cohomologyToIn' _ d (continuous_id.prodMap hα) preimage_univ.ge
    (snd_preimage_subset hS), ← h₁]
  exact (cohomologyInMap_cohomologyInMap_apply _ d (A' := univ) (B' := Prod.snd ⁻¹' S₀)
    (A'' := p ⁻¹' F) (B'' := p ⁻¹' F ∩ S) (continuous_id.prodMap hα)
    (h.continuous_bundleChart (continuous_const (y := s ⟨q x, hx⟩)))
    (h.continuous_bundleChart (continuous_const (y := x))) (fun z => (hαφ z.2).symm)
    _ _ _ _ _ _ _ _ _ y).symm

end Local

variable [ParacompactSpace E] [T2Space E]

/-- **Gluing Thom classes**: a Thom class over a closed set `G` and a closed set `F` with a
trivialization give a Thom class over `G ∪ F`. -/
theorem IsBundleClassOver.exists_union (hV : IsThomFibre V) (hinv : IsFibreInvariant φ q V)
    {G F : Set Z} (hG : IsClosed G) (hF : IsClosed F) (hsec : HasTrivialization p φ q F)
    {y : cohomologyIn PUnit.{1} E (inter_subset_left : p ⁻¹' G ∩ S ⊆ p ⁻¹' G)
      (Smith.fieldCoeff.{v, u} R) d} (hy : IsBundleClassOver V h G y) :
    ∃ z : cohomologyIn PUnit.{1} E (inter_subset_left : p ⁻¹' (G ∪ F) ∩ S ⊆ p ⁻¹' (G ∪ F))
      (Smith.fieldCoeff.{v, u} R) d, IsBundleClassOver V h (G ∪ F) z := by
  obtain ⟨y', hy'⟩ := exists_isBundleClassOver h hF hinv hsec
  have e : (Cech.pairRestrict _ S d (inter_subset_left : p ⁻¹' G ∩ p ⁻¹' F ⊆ _)).hom y =
      (Cech.pairRestrict _ S d (inter_subset_right : p ⁻¹' G ∩ p ⁻¹' F ⊆ _)).hom y' :=
    IsBundleClassOver.eq_of_trivialization (F := G ∩ F) h (hG.inter hF) hV
      (hsec.mono (hG.inter hF) inter_subset_right h.proj_fibre)
      (hy.pairRestrict h inter_subset_left) (hy'.pairRestrict h inter_subset_right)
  obtain ⟨z, hz₁, hz₂⟩ := exists_pairRestrict_eq _ S d (hG.preimage h.continuous_proj)
    (hF.preimage h.continuous_proj) h.isClosed y y' e
  refine ⟨z, fun x hx => ?_⟩
  rcases hx with hx | hx
  · rw [← hy x hx, ← hz₁]
    exact (chartMapOver_pairRestrict h _ d continuous_const subset_union_left (fun _ => hx) z).symm
  · rw [← hy' x hx, ← hz₂]
    exact (chartMapOver_pairRestrict h _ d continuous_const subset_union_right (fun _ => hx) z).symm

variable {N : ℕ} {F : Fin N → Set Z} (hF : ∀ k, IsClosed (F k)) (hcov : ⋃ k, F k = univ)
  (hsec : ∀ k, HasTrivialization p φ q (F k))

include hF hcov hsec in
/-- **Existence of the Thom class of a bundle of fibre pairs** over a union of finitely many closed
sets with trivializations. -/
theorem exists_isBundleClass (hV : IsThomFibre V) (hinv : IsFibreInvariant φ q V) :
    ∃ u : cohomology PUnit.{1} E S (Smith.fieldCoeff.{v, u} R) d, IsBundleClass V h u := by
  classical
  have key : ∀ t : Finset (Fin N), ∃ y : cohomologyIn PUnit.{1} E
      (inter_subset_left : p ⁻¹' (⋃ k ∈ t, F k) ∩ S ⊆ p ⁻¹' (⋃ k ∈ t, F k))
      (Smith.fieldCoeff.{v, u} R) d, IsBundleClassOver V h (⋃ k ∈ t, F k) y := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨0, fun x hx => absurd hx (by simp)⟩
    | insert a t _ ih =>
      rw [Finset.set_biUnion_insert, union_comm]
      obtain ⟨y, hy⟩ := ih
      exact hy.exists_union h hV hinv (isClosed_biUnion_finset fun k _ => hF k) (hF a) (hsec a)
  obtain ⟨y, hy⟩ := key Finset.univ
  have hU : p ⁻¹' (⋃ k ∈ (Finset.univ : Finset (Fin N)), F k) = univ := by simp [hcov]
  -- the classes of `(E, S)` as classes over the whole base
  have hb := (bijective_cohomologyInMap_id (Smith.fieldCoeff.{v, u} R) d (subset_univ S)
    (inter_subset_left : p ⁻¹' (⋃ k ∈ (Finset.univ : Finset (Fin N)), F k) ∩ S ⊆ _)
    (subset_univ _) inter_subset_right hU.symm (by rw [hU, univ_inter])).comp
      (bijective_cohomologyToIn_univ (Smith.fieldCoeff.{v, u} R) d S)
  obtain ⟨w, hw⟩ := hb.2 y
  refine ⟨w, fun x => ?_⟩
  have hx : q x ∈ ⋃ k ∈ (Finset.univ : Finset (Fin N)), F k := by simp [hcov]
  apply (bijective_cohomologyToIn_univ _ d (Prod.snd ⁻¹' S₀ : Set (PUnit.{u + 1} × D))).1
  rw [← hy x hx, ← hw, ← cohomologyInMap_cohomologyToIn' _ d (h.continuous_fibreMap x)
    preimage_univ.ge (h.fibreMap_subset x) w]
  exact (cohomologyInMap_cohomologyInMap_apply _ d
    (A' := p ⁻¹' (⋃ k ∈ (Finset.univ : Finset (Fin N)), F k))
    (B' := p ⁻¹' (⋃ k ∈ (Finset.univ : Finset (Fin N)), F k) ∩ S)
    (A'' := univ) (B'' := S) (h.continuous_bundleChart (continuous_const (y := x))) continuous_id
    (h.continuous_fibreMap x) (fun _ => rfl) _ _ _ _ _ _ _ _ _ _).symm

end Existence

end TopComb.Cech.EvenThom
