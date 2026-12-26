module

public import Mathlib.RingTheory.Flat.TorsionFree
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor
public import TopComb.Nerve.FiberLemma
public import TopComb.PosetProducts.SimplicialJoin
public import TopComb.Simplicial.OrientedChains
public import TopComb.SimplicialTopology.LowDegreeHomology

/-!
# Reduced and unreduced simplicial homology

Let `K` be a simplicial complex whose vertices are linearly ordered, and `R` a commutative ring.

* `ReducedHomology R K j` is the reduced homology `H̃_{j-1}(K; R)`, the homology in degree `j` of
  the augmented chain complex of `K`, whose chains in degree `j` are the linear combinations of the
  faces with `j` vertices, the empty face included. So the group in degree `j = 0` is
  `H̃_{-1}(K; R)`, which is `R` for the complex without faces (`nonempty_reducedHomology_bot_zero`)
  and `0` for all other complexes (`subsingleton_reducedHomology_zero`).
* `nonempty_reducedHomology_map_equiv`: the reduced homology does not depend on the order and does
  not change if the vertices are renamed.
* `nonempty_reducedHomology_join_equiv`: **the Künneth theorem for joins** over a principal ideal
  domain. If for all `p + q = n - 1` one of `H_p` of `K` and `H_q` of `L` is torsion-free, then
  `H_n(K * L)` is the direct sum of the tensor products `H_p(K) ⊗ H_q(L)` for `p + q = n`, where
  the degree is the number of vertices. The complexes may be empty.
* `nonempty_homology_zero_equiv`, `nonempty_homology_succ_equiv`: the unreduced homology, the
  homology of `TauCeti.orderedSimplicialChainComplex`, is free on the components of `K` in degree
  `0` and agrees with the reduced homology in positive degrees.
* `componentsEquiv`, `connectedComponentsEquiv`: the components of a complex are the path components
  and the connected components of its space.
* `nonempty_reducedHomology_equiv_of_homotopyEquiv`, `nonempty_homology_equiv_of_homotopyEquiv`:
  complexes of the same homotopy type have isomorphic homology.

## References

* J. Milnor, *Construction of universal bundles, II*, Ann. of Math. 63 (1956), 430–436.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti
  TauCeti.PreAbstractSimplicialComplex Finsupp CategoryTheory
open scoped TensorProduct DirectSum ContinuousMap

universe u

namespace TopComb.SimplicialTopology

open SetChain PosetProducts

section Definition

variable {α β : Type u} [LinearOrder α] [LinearOrder β] (R : Type u) [CommRing R]

/-- The reduced homology `H̃_{j-1}(K; R)` of a simplicial complex: the homology in degree `j` of the
augmented chain complex of `K`, graded by the number of vertices of the faces. -/
abbrev ReducedHomology (K : PreAbstractSimplicialComplex α) (j : ℕ) : ModuleCat.{u} R :=
  (faceComplex R (S := augFaces K) augFaces_down).homology j

/-- The reduced homology in terms of cycles modulo boundaries. -/
def reducedHomologyEquiv (K : PreAbstractSimplicialComplex α) (d : ℕ) :
    RedHom R (augFaces K) d ≃ₗ[R] ReducedHomology R K (d + 1) :=
  faceComplexHomologyEquiv R augFaces_down d

variable {R}

theorem subsingleton_reducedHomology_zero {K : PreAbstractSimplicialComplex α} {s : Finset α}
    (hs : s ∈ K) : Subsingleton (ReducedHomology R K 0) := by
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hs).1
  exact subsingleton_homology_zero R augFaces_down (v := v) (.inr (singleton_mem_of_mem hs hv))

theorem subsingleton_reducedHomology_of_card_lt {K : PreAbstractSimplicialComplex α} {j : ℕ}
    (hj : 0 < j) (hK : ∀ s ∈ K, s.card < j) : Subsingleton (ReducedHomology R K j) := by
  obtain ⟨d, rfl⟩ : ∃ d, j = d + 1 := ⟨j - 1, by omega⟩
  have : Subsingleton (RedHom R (augFaces K) d) := by
    refine subsingleton_redHom_of_card_le R ?_
    rintro s (rfl | hs)
    · simp
    · exact Nat.lt_succ_iff.1 (hK s hs)
  exact (reducedHomologyEquiv R K d).symm.subsingleton

/-- The complex without faces has `H̃_{-1} = R`. -/
theorem nonempty_reducedHomology_bot_zero :
    Nonempty (ReducedHomology R (⊥ : PreAbstractSimplicialComplex α) 0 ≃ₗ[R] R) := by
  let S : Set (Finset α) := augFaces ⊥
  let C := faceComplex R (S := S) augFaces_down
  have hS1 : faces S 1 = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro s ⟨rfl | hs, hc⟩
    · simp at hc
    · exact hs
  have : Unique (faces S 0) :=
    { default := ⟨∅, .inl rfl, Finset.card_empty⟩
      uniq := fun s => Subtype.ext (Finset.card_eq_zero.1 s.2.2) }
  let e₀ : faceChains R S 0 ≃ₗ[R] R :=
    (Finsupp.supportedEquivFinsupp (faces S 0)).trans (Finsupp.uniqueLinearEquiv R R default)
  have hd : LinearMap.ker (C.d 0 0).hom = ⊤ := by
    rw [C.shape 0 0 (by simp)]
    exact LinearMap.ker_zero
  let e₁ : R ≃ₗ[R] LinearMap.ker (C.d 0 0).hom :=
    e₀.symm.trans (LinearEquiv.ofTop _ hd).symm
  have hd1 (x : C.X 1) : x = 0 := by
    refine Subtype.ext (Finsupp.ext fun s => ?_)
    by_contra h
    have h1 : s ∈ faces S 1 := ((supp_iff R).1 (show faceChains R S 1 from x).2 s h)
    rw [hS1] at h1
    exact h1
  refine ⟨(e₁.trans (LinearEquiv.ofBijective (C.moduleCatKerHomologyClass (n := 0) (m := 0)
    (by simp)) ⟨?_, C.moduleCatKerHomologyClass_surjective _⟩)).symm⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  obtain ⟨⟨_, y, rfl⟩, hy⟩ := (C.exact_inclusion_moduleCatKerHomologyClass (n := 0)
    (m := 0) (p := 1) (by simp) (by simp) z).1 hz
  rw [← hy]
  refine Subtype.ext ?_
  change (C.d 1 0).hom y = 0
  rw [hd1 y, map_zero]

/-- The homology groups in the degrees below `m` vanish if and only if `K` is acyclic below `m` in
the sense of `IsAcyclicBelow`. -/
theorem isAcyclicBelow_iff_subsingleton_reducedHomology [Nontrivial R]
    {K : PreAbstractSimplicialComplex α} {m : ℕ} :
    IsAcyclicBelow R K m ↔ ∀ j < m, Subsingleton (ReducedHomology R K j) := by
  have key (d : ℕ) : Acyc R (augFaces K) (d + 1) ↔ Subsingleton (ReducedHomology R K (d + 1)) :=
    subsingleton_redHom_iff.symm.trans (reducedHomologyEquiv R K d).toEquiv.subsingleton_congr
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact iff_of_true (fun _ j hj => absurd hj (Nat.not_lt_zero j))
      fun j hj => absurd hj (Nat.not_lt_zero j)
  by_cases hK : K = ⊥
  · subst hK
    refine iff_of_false (fun h => ?_) fun h => ?_
    · obtain ⟨v, hv⟩ := (h.mono hm).exists_mem
      exact hv
    · obtain ⟨e⟩ := nonempty_reducedHomology_bot_zero (α := α) (R := R)
      have := h 0 hm
      exact not_subsingleton R e.symm.toEquiv.subsingleton
  · obtain ⟨s, hs⟩ := exists_mem_of_ne_bot hK
    rw [isAcyclicBelow_iff]
    refine forall₂_congr fun j _ => ?_
    rcases j with _ | d
    · exact iff_of_true (isAcyclicBelow_iff.1 (isAcyclicBelow_one_of_mem hs) 0 one_pos)
        (subsingleton_reducedHomology_zero hs)
    · exact key d

/-! ### Independence of the order -/

omit [LinearOrder α] in
theorem eq_bot_of_forall_notMem {K : PreAbstractSimplicialComplex α} (h : ∀ s, s ∉ K) :
    K = ⊥ := by
  by_contra hK
  obtain ⟨s, hs⟩ := exists_mem_of_ne_bot hK
  exact h s hs

/-- The reduced homology does not depend on the linear order of the vertices, and it does not change
if the vertices are renamed. -/
theorem nonempty_reducedHomology_map_equiv {f : α → β} (hf : Function.Injective f)
    (K : PreAbstractSimplicialComplex α) (j : ℕ) :
    Nonempty (ReducedHomology R K j ≃ₗ[R] ReducedHomology R (K.map f) j) := by
  classical
  rcases j with _ | d
  · by_cases hK : K = ⊥
    · subst hK
      have h : (⊥ : PreAbstractSimplicialComplex α).map f = ⊥ :=
        eq_bot_of_forall_notMem fun s hs => by
          obtain ⟨t, ht, -⟩ := mem_map_iff.1 hs
          exact ht
      rw [h]
      obtain ⟨e⟩ := nonempty_reducedHomology_bot_zero (α := α) (R := R)
      obtain ⟨e'⟩ := nonempty_reducedHomology_bot_zero (α := β) (R := R)
      exact ⟨e.trans e'.symm⟩
    · obtain ⟨s, hs⟩ := exists_mem_of_ne_bot hK
      have h₁ := subsingleton_reducedHomology_zero (R := R) hs
      have h₂ := subsingleton_reducedHomology_zero (R := R) (K := K.map f) (s := s.image f)
        (mem_map_iff.2 ⟨s, hs, rfl⟩)
      exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  · obtain ⟨e⟩ := nonempty_simplicialRedHom_equiv (R := R) K d
    obtain ⟨e'⟩ := nonempty_simplicialRedHom_equiv_map (R := R) hf K d
    exact ⟨(reducedHomologyEquiv R K d).symm.trans
      (e.symm.trans (e'.trans (reducedHomologyEquiv R (K.map f) d)))⟩

end Definition

/-! ### The Künneth theorem for joins -/

section Kunneth

open MonoidalCategory Limits HomologicalComplex

/-- The torsion product `Tor₁(X, M)` vanishes if `M` is flat. -/
theorem isZero_tor_one_of_flat_right {A : Type u} [CommRing A] (X M : ModuleCat.{u} A)
    [Module.Flat A M] : IsZero (((Tor (ModuleCat.{u} A) 1).obj X).obj M) := by
  have hs := Finsupp.linearCombination_id_surjective A X
  exact (LinearMap.shortExact_shortComplexKer hs).isZero_Tor_one_X₃ M
    (ModuleCat.isZero_Tor_succ_of_flat _ _ 0)
    (Module.Flat.rTensor_preserves_injective_linearMap _ (Submodule.subtype_injective _))

variable {α β : Type u} [LinearOrder α] [LinearOrder β] {R : Type u} [CommRing R] [IsDomain R]
  [IsPrincipalIdealRing R]

theorem isZero_homologyTor (C D : ChainComplex (ModuleCat.{u} R) ℕ) (m : ℕ)
    (h : ∀ p q, p + q = m → Module.IsTorsionFree R (C.homology p) ∨
      Module.IsTorsionFree R (D.homology q)) : IsZero (homologyTor C D m) := by
  have hflat (M : ModuleCat.{u} R) (hM : Module.IsTorsionFree R M) : Module.Flat R M :=
    Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr
      (Submodule.isTorsionFree_iff_torsion_eq_bot.1 hM)
  refine (IsZero.iff_id_eq_zero _).2 (GradedObject.mapBifunctorMapObj_ext _ _ fun p q hpq => ?_)
  refine IsZero.eq_of_src ?_ _ _
  rcases h p q hpq with h | h
  · have := hflat _ h
    exact ModuleCat.isZero_Tor_succ_of_flat _ _ 0
  · have := hflat _ h
    exact isZero_tor_one_of_flat_right _ _

/-- **The Künneth theorem for joins** over a principal ideal domain. If for all `p + q = n - 1` one
of the groups `H_p(K)` and `H_q(L)` is torsion-free, then `H_n(K * L)` is the direct sum of the
groups `H_p(K) ⊗ H_q(L)` with `p + q = n`. Here `H_j` is `H̃_{j-1}`, the homology graded by the
number of vertices. -/
theorem nonempty_reducedHomology_join_equiv [LinearOrder (α ⊕ β)]
    (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β) (n : ℕ)
    (h : ∀ p q, p + q + 1 = n → Module.IsTorsionFree R (ReducedHomology R K p) ∨
      Module.IsTorsionFree R (ReducedHomology R L q)) :
    Nonempty ((⨁ x : Finset.antidiagonal n,
      ReducedHomology R K x.1.1 ⊗[R] ReducedHomology R L x.1.2) ≃ₗ[R]
        ReducedHomology R (K.join L) n) := by
  classical
  let f : α ⊕ β → α ⊕ₗ β := toLex
  obtain ⟨e₀⟩ := nonempty_reducedHomology_map_equiv (R := R) (f := f) toLex.injective (K.join L) n
  rcases n with _ | m
  · -- degree zero
    by_cases hKL : K = ⊥ ∧ L = ⊥
    · obtain ⟨rfl, rfl⟩ := hKL
      have hj : (⊥ : PreAbstractSimplicialComplex α).join (⊥ : PreAbstractSimplicialComplex β) =
          ⊥ := eq_bot_of_forall_notMem fun s hs => by
        obtain ⟨hne, h₁, h₂⟩ := mem_join_iff.1 hs
        have h₁ : s.toLeft = ∅ := h₁.resolve_right id
        have h₂ : s.toRight = ∅ := h₂.resolve_right id
        rw [← Finset.toLeft_disjSum_toRight (u := s), h₁, h₂] at hne
        simp at hne
      rw [hj]
      obtain ⟨e₁⟩ := nonempty_reducedHomology_bot_zero (α := α) (R := R)
      obtain ⟨e₂⟩ := nonempty_reducedHomology_bot_zero (α := β) (R := R)
      obtain ⟨e₃⟩ := nonempty_reducedHomology_bot_zero (α := α ⊕ β) (R := R)
      let i₀ : Finset.antidiagonal 0 := ⟨(0, 0), by simp⟩
      have hi₀ (x : Finset.antidiagonal 0) : x = i₀ :=
        Subtype.ext (by simpa using x.2 : x.1 = (0, 0))
      let π := DirectSum.component R (Finset.antidiagonal 0) (fun x => ReducedHomology R
        (⊥ : PreAbstractSimplicialComplex α) x.1.1 ⊗[R] ReducedHomology R
          (⊥ : PreAbstractSimplicialComplex β) x.1.2) i₀
      have hπ : Function.Bijective π := by
        refine ⟨fun a b hab => DFinsupp.ext fun x => ?_, fun x =>
          ⟨DirectSum.lof R _ _ i₀ x, DirectSum.component.lof_self R _ _⟩⟩
        obtain rfl := hi₀ x
        exact hab
      exact ⟨(LinearEquiv.ofBijective π hπ).trans
        (((TensorProduct.congr e₁ e₂).trans (TensorProduct.lid R R)).trans e₃.symm)⟩
    · have h₁ : Subsingleton (ReducedHomology R (K.join L) 0) := by
        rw [not_and_or] at hKL
        rcases hKL with hK | hL
        · obtain ⟨s, hs⟩ := exists_mem_of_ne_bot (join_ne_bot (L := L) hK)
          exact subsingleton_reducedHomology_zero hs
        · obtain ⟨s, hs⟩ := exists_mem_of_ne_bot hL
          exact subsingleton_reducedHomology_zero (s := Finset.disjSum ∅ s) (disjSum_mem_join_iff.2
            ⟨by simpa using (L.isRelLowerSet_faces hs).1, .inl rfl, .inr hs⟩)
      have h₂ (x : Finset.antidiagonal 0) : Subsingleton
          (ReducedHomology R K x.1.1 ⊗[R] ReducedHomology R L x.1.2) := by
        obtain ⟨⟨p, q⟩, hx⟩ := x
        obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by simpa using hx
        rw [not_and_or] at hKL
        rcases hKL with hK | hL
        · obtain ⟨s, hs⟩ := exists_mem_of_ne_bot hK
          have := subsingleton_reducedHomology_zero (R := R) hs
          infer_instance
        · obtain ⟨s, hs⟩ := exists_mem_of_ne_bot hL
          have := subsingleton_reducedHomology_zero (R := R) hs
          infer_instance
      have h₃ : Subsingleton (⨁ x : Finset.antidiagonal 0,
          ReducedHomology R K x.1.1 ⊗[R] ReducedHomology R L x.1.2) :=
        ⟨fun a b => DFinsupp.ext fun x => Subsingleton.elim _ _⟩
      exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  · -- positive degrees
    have hU := fun u => mem_augFaces_join_lex_iff (K := K) (L := L) (f := id) (g := id) (u := u)
    rw [show (fun x : α ⊕ β => (toLex (Sum.map id id x) : α ⊕ₗ β)) = f by
      funext x; simp [f]] at hU
    simp only [PreAbstractSimplicialComplex.map_id] at hU
    let C := faceComplex R (S := augFaces K) augFaces_down
    let D := faceComplex R (S := augFaces L) augFaces_down
    have hT := isZero_homologyTor C D m fun p q hpq => h p q (by omega)
    have hse := homologyKunnethShortComplex_shortExact C D m
    have hmono := hse.mono_f
    have hepi : Epi (homologyKunneth C D (m + 1)) :=
      hse.exact.epi_f (hT.eq_of_tgt _ _)
    have hiso : IsIso (homologyKunneth C D (m + 1)) := isIso_of_mono_of_epi _
    let e : Finset.antidiagonal (m + 1) → (fun x : ℕ × ℕ => x.1 + x.2) ⁻¹' {m + 1} := fun x =>
      ⟨x.1, Finset.mem_antidiagonal.1 x.2⟩
    obtain ⟨F, -⟩ := exists_directSum_equiv_of_subsingleton (R := R) e
      (fun a b hab => by
        have h' := congrArg Subtype.val hab
        exact Subtype.ext h')
      (fun x => C.homology x.1.1 ⊗[R] D.homology x.1.2) fun x hx =>
        (hx ⟨x.1, Finset.mem_antidiagonal.2 x.2⟩ rfl).elim
    exact ⟨F.trans ((kunnethEquiv C D (m + 1) hiso).trans
      ((homologyMapIso (joinComplexIso R (fun a b => Sum.Lex.inl_lt_inr a b) augFaces_down
        augFaces_down hU) (m + 1)).toLinearEquiv.trans e₀.symm))⟩

/-- The Künneth theorem for joins, as an isomorphism of abelian groups. -/
theorem nonempty_reducedHomology_join_addEquiv [LinearOrder (α ⊕ β)]
    (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β) (n : ℕ)
    (h : ∀ p q, p + q + 1 = n → Module.IsTorsionFree R (ReducedHomology R K p) ∨
      Module.IsTorsionFree R (ReducedHomology R L q)) :
    Nonempty (ReducedHomology R (K.join L) n ≃+ ⨁ x : Finset.antidiagonal n,
      ReducedHomology R K x.1.1 ⊗[R] ReducedHomology R L x.1.2) :=
  (nonempty_reducedHomology_join_equiv K L n h).map (·.symm.toAddEquiv)

end Kunneth

/-! ### Unreduced homology -/

section Unreduced

open Limits

variable {α : Type} [LinearOrder α] (R : Type) [CommRing R] (K : AbstractSimplicialComplex α)

/-- The coefficients of a chain of vertices, summed over the components of the complex. -/
def vertexCellSum : OrderedSimplicialChain K R 0 →ₗ[R] (VertexComponents.Components K →₀ R) :=
  componentSum R K ∘ₗ toSet K R 0

theorem vertexCellSum_eq_zero_iff (z : OrderedSimplicialChain K R 0) :
    vertexCellSum R K z = 0 ↔ ∃ y, OrderedSimplicialChain.boundary R 0 y = z := by
  have hz : supp R (augFaces K.toPreAbstractSimplicialComplex) 1 (toSet K R 0 z) := by
    change toSet K R 0 z ∈ Finsupp.supported R R (faces (cxFaces K) 1)
    rw [← range_toSet]
    exact LinearMap.mem_range_self _ _
  refine (componentSum_eq_zero_iff R K hz).trans ⟨?_, ?_⟩
  · rintro ⟨c, hc, hcz⟩
    obtain ⟨y, rfl⟩ : c ∈ LinearMap.range (toSet K R 1) := by
      rw [range_toSet]
      exact hc
    exact ⟨y, toSet_injective R 0 (by rw [toSet_boundary]; exact hcz)⟩
  · rintro ⟨y, rfl⟩
    refine ⟨toSet K R 1 y, ?_, (toSet_boundary R 0 y).symm⟩
    change toSet K R 1 y ∈ Finsupp.supported R R (faces (cxFaces K) 2)
    rw [← range_toSet]
    exact LinearMap.mem_range_self _ _

theorem vertexCellSum_surjective : Function.Surjective (vertexCellSum R K) := by
  intro x
  obtain ⟨y, hy⟩ : componentSection R K x ∈ LinearMap.range (toSet K R 0) := by
    rw [range_toSet]
    exact supp_componentSection R K x
  exact ⟨y, by rw [vertexCellSum, LinearMap.comp_apply, hy, componentSum_componentSection]⟩

/-- **The homology in degree zero** is free on the components of the complex. -/
theorem nonempty_homology_zero_equiv :
    Nonempty ((orderedSimplicialChainComplex K R).homology 0 ≃ₗ[R]
      (VertexComponents.Components K →₀ R)) := by
  let C := orderedSimplicialChainComplex K R
  let N := ModuleCat.of R (VertexComponents.Components K →₀ R)
  let g : C.X 0 ⟶ N :=
    eqToHom (orderedSimplicialChainComplex_X R 0) ≫ ModuleCat.ofHom (vertexCellSum R K)
  have hg : eqToHom (orderedSimplicialChainComplex_X R 0).symm ≫ g ≫ (Iso.refl N).hom =
      ModuleCat.ofHom (vertexCellSum R K) := by simp [g]
  have w : C.d 1 0 ≫ g = 0 := by
    have h : ModuleCat.ofHom (OrderedSimplicialChain.boundary (K := K) R 0) ≫
        ModuleCat.ofHom (vertexCellSum R K) = 0 :=
      ModuleCat.hom_ext (LinearMap.ext fun y => (vertexCellSum_eq_zero_iff R K _).2 ⟨y, rfl⟩)
    change (orderedSimplicialChainComplex K R).d (0 + 1) 0 ≫ g = 0
    rw [orderedSimplicialChainComplex_d]
    simp [g, h]
  have hex : (ShortComplex.mk _ g w).Exact :=
    (exact_orderedSimplicialChainComplex_d_iff R w (Iso.refl N) hg).2 fun z hz =>
      (vertexCellSum_eq_zero_iff R K z).1 hz
  have hepi : Epi g := by
    have : Epi (ModuleCat.ofHom (vertexCellSum R K)) :=
      (ModuleCat.epi_iff_surjective _).2 (vertexCellSum_surjective R K)
    exact epi_comp _ _
  exact ⟨((C.isoHomologyι₀.trans ((C.opcyclesIsCokernel 1 0 (by simp)).coconePointUniqueUpToIso
    hex.gIsCokernel))).toLinearEquiv⟩

/-- In positive degrees the reduced homology is the homology. -/
theorem nonempty_homology_succ_equiv (i : ℕ) :
    Nonempty ((orderedSimplicialChainComplex K R).homology (i + 1) ≃ₗ[R]
      ReducedHomology R K.toPreAbstractSimplicialComplex (i + 2)) :=
  ⟨((orderedSimplicialHomologyIsoSingularHomology K R (i + 1)).toLinearEquiv.trans
    (redHomSingularLinearEquiv K R i).symm).trans
      (reducedHomologyEquiv R K.toPreAbstractSimplicialComplex (i + 1))⟩

/-- For a complex with a vertex, `H_0(K; R)` is the sum of `H̃_0(K; R)` and `R`. -/
theorem nonempty_homology_zero_equiv_prod [Nonempty α] :
    Nonempty ((orderedSimplicialChainComplex K R).homology 0 ≃ₗ[R]
      ReducedHomology R K.toPreAbstractSimplicialComplex 1 × R) := by
  obtain ⟨v⟩ := ‹Nonempty α›
  obtain ⟨e⟩ := nonempty_homology_zero_equiv R K
  exact ⟨e.trans (((chainsModBoundariesEquiv R K).symm.trans (redHomZeroProdEquiv R K v).symm).trans
    ((reducedHomologyEquiv R K.toPreAbstractSimplicialComplex 0).prodCongr (LinearEquiv.refl R R)))⟩

/-! ### Components -/

section Components

variable {V : Type*} [DecidableEq V] (K : AbstractSimplicialComplex V)

omit [DecidableEq V] in
/-- Two points of one closed simplex are joined by a path. -/
theorem joined_of_support_subset {x y : K.Realization} {τ : Finset V} (hτ : τ ∈ K)
    (hx : x.1.support ⊆ τ) (hy : y.1.support ⊆ τ) : Joined x y := by
  classical
  have h := Nerve.homotopic_of_forall_support_subset (K := (⊥ : AbstractSimplicialComplex Unit))
    (.const _ x) (.const _ y) fun _ => ⟨τ, hτ, fun _ => ⟨hx, hy⟩⟩
  have : Nonempty (⊥ : AbstractSimplicialComplex Unit).Realization := ⟨vertex _ ()⟩
  exact ContinuousMap.homotopic_const_iff.1 h

omit [DecidableEq V] in
/-- A point of the space of a complex is joined by a path with every vertex of its carrier. -/
theorem joined_vertex_of_mem_star {x : K.Realization} {v : V} (hx : x ∈ Stars.star K v) :
    Joined x (K.vertex v) := by
  refine joined_of_support_subset K (K.support_mem x) subset_rfl ?_
  rw [vertex_val, Finsupp.support_single _ one_ne_zero, Finset.singleton_subset_iff,
    Finsupp.mem_support_iff]
  exact ne_of_gt hx

theorem joined_vertex_vertex {v w : V} (h : ({v, w} : Finset V) ∈ K) :
    Joined (K.vertex v) (K.vertex w) := by
  refine joined_of_support_subset K h ?_ ?_ <;>
    rw [vertex_val, Finsupp.support_single _ one_ne_zero] <;> simp

/-- The components of a complex, the classes of vertices generated by the edges, are the path
components of its space. -/
def componentsEquiv : VertexComponents.Components K ≃ ZerothHomotopy K.Realization where
  toFun := Quot.lift (fun v => ZerothHomotopy.mk (K.vertex v))
    fun _ _ h => Quotient.sound (joined_vertex_vertex K h)
  invFun := ZerothHomotopy.lift (VertexComponents.component K)
    fun {_ _} p => VertexComponents.component_of_joined K ⟨p⟩
  left_inv u := by
    induction u using Quot.ind with
    | _ v => exact VertexComponents.component_on_star K (VertexComponents.vertex_mem_star K v)
  right_inv u := by
    induction u using ZerothHomotopy.rec with
    | mk x =>
      exact Quotient.sound (joined_vertex_of_mem_star K (VertexComponents.mem_star K x)).symm

/-- The components of a complex are the connected components of its space. -/
def connectedComponentsEquiv :
    VertexComponents.Components K ≃ ConnectedComponents K.Realization :=
  (componentsEquiv K).trans <| .ofBijective ZerothHomotopy.toConnectedComponents ⟨by
    intro x y h
    induction x using ZerothHomotopy.rec with | mk x => ?_
    induction y using ZerothHomotopy.rec with | mk y => ?_
    have hxy : x ∈ connectedComponent y :=
      ConnectedComponents.coe_eq_coe'.1 h
    have hc := (VertexComponents.component_locally_constant K).apply_eq_of_isPreconnected
      isPreconnected_connectedComponent hxy mem_connectedComponent
    exact (componentsEquiv K).symm.injective hc, ZerothHomotopy.toConnectedComponents_surjective⟩

end Components

/-! ### Homotopy invariance -/

variable {K} {β : Type} [LinearOrder β] {L : AbstractSimplicialComplex β}

/-- Complexes of the same homotopy type have isomorphic homology. -/
theorem nonempty_homology_equiv_of_homotopyEquiv (e : K.Realization ≃ₕ L.Realization) (i : ℕ) :
    Nonempty ((orderedSimplicialChainComplex K R).homology i ≃ₗ[R]
      (orderedSimplicialChainComplex L R).homology i) :=
  ⟨((orderedSimplicialHomologyIsoSingularHomology K R i).trans
    ((e.singularHomologyIso (ModuleCat.of R R) i).trans
      (orderedSimplicialHomologyIsoSingularHomology L R i).symm)).toLinearEquiv⟩

/-- Complexes of the same homotopy type have isomorphic reduced homology. -/
theorem nonempty_reducedHomology_equiv_of_homotopyEquiv (e : K.Realization ≃ₕ L.Realization)
    (j : ℕ) : Nonempty (ReducedHomology R K.toPreAbstractSimplicialComplex j ≃ₗ[R]
      ReducedHomology R L.toPreAbstractSimplicialComplex j) := by
  rcases j with _ | _ | i
  · rcases isEmpty_or_nonempty α with hα | hα
    · have hβ : IsEmpty β := by
        by_contra hβ
        rw [not_isEmpty_iff] at hβ
        obtain ⟨x⟩ : Nonempty K.Realization :=
          ⟨e.symm (L.vertex (Classical.choice hβ))⟩
        exact hα.elim (VertexComponents.supportVertex K x)
      have h₁ : K.toPreAbstractSimplicialComplex = ⊥ := eq_bot_of_forall_notMem fun s hs =>
        hα.elim (K.isRelLowerSet_faces hs).1.choose
      have h₂ : L.toPreAbstractSimplicialComplex = ⊥ := eq_bot_of_forall_notMem fun s hs =>
        hβ.elim (L.isRelLowerSet_faces hs).1.choose
      rw [h₁, h₂]
      obtain ⟨e₁⟩ := nonempty_reducedHomology_bot_zero (α := α) (R := R)
      obtain ⟨e₂⟩ := nonempty_reducedHomology_bot_zero (α := β) (R := R)
      exact ⟨e₁.trans e₂.symm⟩
    · obtain ⟨v⟩ := hα
      obtain ⟨y⟩ : Nonempty L.Realization := ⟨e (K.vertex v)⟩
      have h₁ := subsingleton_reducedHomology_zero (R := R)
        (K := K.toPreAbstractSimplicialComplex) (K.singleton_mem v)
      have h₂ := subsingleton_reducedHomology_zero (R := R)
        (K := L.toPreAbstractSimplicialComplex)
        (L.singleton_mem (VertexComponents.supportVertex L y))
      exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  · let f : VertexComponents.Components K ≃ VertexComponents.Components L :=
      (componentsEquiv K).trans
        (e.zerothHomotopyCongr.trans (componentsEquiv L).symm)
    have h : (LinearMap.ker (coefficientSum R (VertexComponents.Components K))).map
        (Finsupp.domLCongr f).toLinearMap =
          LinearMap.ker (coefficientSum R (VertexComponents.Components L)) := by
      have h' : coefficientSum R (VertexComponents.Components K) =
          coefficientSum R (VertexComponents.Components L) ∘ₗ
            (Finsupp.domLCongr f).toLinearMap := by
        refine Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_
        simp
      rw [h', LinearMap.ker_comp, Submodule.map_comap_eq_of_surjective
        (Finsupp.domLCongr f).surjective]
    exact ⟨((reducedHomologyEquiv R K.toPreAbstractSimplicialComplex 0).symm.trans
      ((redHomZeroEquiv R K).trans ((LinearEquiv.ofSubmodules (Finsupp.domLCongr f) _ _ h).trans
        (redHomZeroEquiv R L).symm))).trans
          (reducedHomologyEquiv R L.toPreAbstractSimplicialComplex 0)⟩
  · obtain ⟨e₁⟩ := nonempty_homology_succ_equiv R K i
    obtain ⟨e₂⟩ := nonempty_homology_succ_equiv R L i
    obtain ⟨e₃⟩ := nonempty_homology_equiv_of_homotopyEquiv R e (i + 1)
    exact ⟨e₁.symm.trans (e₃.trans e₂)⟩

end Unreduced

end TopComb.SimplicialTopology
