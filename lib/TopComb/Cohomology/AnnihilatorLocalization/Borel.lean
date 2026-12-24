module

public import TopComb.Cohomology.AnnihilatorLocalization.Cover
public import TopComb.Cohomology.AnnihilatorLocalization.Square
public import TopComb.LocalizationFamilies.CoefficientFamily
public import TopComb.GCW.BorelCellLocalization

/-!
# The localization theorem for the family defined by a module theory

Let `S` be a multiplicative set of homogeneous classes of `H*(BG; k)` and `M` an arbitrary
`k`-module. The localization theorem for `H*_G(-; M)` holds for spaces whose orbits `G/H` satisfy
`s · H*_G(G/H; M) = 0` for some `s ∈ S`: for closed taut subspaces
(`TopComb.annihilatorLocalization`) and for relative `G`-complexes
(`TopComb.OrbitCover.annihilatorLocalization`). The class `s` itself need not vanish in
`H*_G(G/H; k)`.

This belongs to T. tom Dieck, *Transformation Groups*, III.(3.15), Exercise 4, p. 197.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory TauCeti AlgebraicTopology Topology Set MulAction

namespace TopComb

open PairLocalization CoverLocalization

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X] {k : Type} [CommRing k]
  {M : ModuleCat.{0} k} {S : Set (BorelClass G k)}

local notation "𝕜" => (ModuleCat.of k k)

/-- If `s` annihilates `H*_G(G/H; M)`, its square annihilates the cohomology of every subset of the
Borel construction over an open invariant set that maps to `G/H`. -/
theorem kills_mul_self {U : Type} [TopologicalSpace U] [MulAction G U] {H : Subgroup G}
    {s : BorelClass G k} (hs : ∀ q (y : borelCohomology G (DiscreteOrbit H) 𝕜 k M q),
      borelCupAction k M s.1 q (s.1 + q) rfl s.2 y = 0)
    (f : EquivariantMap G U (DiscreteOrbit H)) (i : EquivariantMap G U X)
    (hi : IsOpenEmbedding (borelMap i)) :
    Kills (TopCat.ofHom (borelBaseProj G X)) M (mul s s) (range (borelMap i)) := by
  intro W hW n m h x
  let φ : C(W, borelSpace G (DiscreteOrbit H)) :=
    ((borelMap f).comp (rangeInv hi)).comp (ContinuousMap.inclusion hW)
  have hφ : (borelBaseProj G (DiscreteOrbit H)).comp φ =
      (borelBaseProj G X).comp (ContinuousMap.subtypeVal W) := by
    have h1 : (borelBaseProj G (DiscreteOrbit H)).comp φ = ((borelBaseProj G X).comp
        ((borelMap i).comp (rangeInv hi))).comp (ContinuousMap.inclusion hW) := by
      simp only [φ, ← ContinuousMap.comp_assoc, borelBaseProj_comp_borelMap]
    rw [h1, comp_rangeInv]
    rfl
  have hc : pull 𝕜 (over (TopCat.ofHom (borelBaseProj G X)) W) s.1 s.2 =
      TopCat.singularCohomologyMap (TopCat.ofHom φ) s.1
        (TopCat.singularCohomologyMap (TopCat.ofHom (borelBaseProj G (DiscreteOrbit H))) s.1
          s.2) := by
    refine Eq.trans ?_ (singularCohomologyMap_comp_apply 𝕜 φ _ s.2)
    exact congrArg (fun g ↦ TopCat.singularCohomologyMap (TopCat.ofHom g) s.1 s.2) hφ.symm
  have h' : s.1 + s.1 + n = m := h
  refine (absCup_mul _ s s rfl (by omega) h x).trans ?_
  unfold absCup
  rw [hc]
  refine singularCup_square_eq_zero (TopCat.ofHom φ) _ (fun q n h y ↦ ?_) _ _ x
  subst h
  exact hs q y

variable [ContinuousConstSMul G X]

/-- **The localization theorem for the family of a module theory.** Let `A` be a closed invariant
subset of `X`, taut for `H*_G(-; M)`, and let `X ∖ A` be the union of finitely many open invariant
sets `U j` with equivariant maps `U j → G/H j` such that some element of `S` annihilates
`H*_G(G/H j; M)`. Then `S⁻¹H*_G(X; M) → S⁻¹H*_G(A; M)` is an isomorphism. -/
theorem annihilatorLocalization (hS : IsMultiplicative S) {A : SubMulAction G X}
    (hA : IsClosed (A : Set X)) (htaut : IsBorelTaut M A) {r : ℕ}
    (U : Fin r → SubMulAction G (subMulActionCompl A)) (H : Fin r → Subgroup G)
    (hU : ∀ j, IsOpen (U j : Set (subMulActionCompl A))) (hcov : ∀ x, ∃ j, x ∈ U j)
    (hH : ∀ j, H j ∈ annihilatorFamily M S)
    (hf : ∀ j, Nonempty (EquivariantMap G (U j) (DiscreteOrbit (H j)))) :
    IsBorelLocalIso M S (Volovikov.subMulActionIncl A) := by
  let i (j : Fin r) : EquivariantMap G (U j) X :=
    (Volovikov.subMulActionIncl (subMulActionCompl A)).comp (Volovikov.subMulActionIncl (U j))
  have hi (j) : IsOpenEmbedding (borelMap (i j)) := by
    rw [borelMap_comp]
    exact (Volovikov.isOpenEmbedding_borelMap_subMulActionIncl _ hA.isOpen_compl).comp
      (Volovikov.isOpenEmbedding_borelMap_subMulActionIncl _ (hU j))
  let l : List (Set (borelSpace G X)) := List.ofFn fun j ↦ range (borelMap (i j))
  have hl : ∀ D ∈ l, IsOpen D ∧
      ∃ s ∈ S, Kills (TopCat.ofHom (borelBaseProj G X)) M s D := by
    intro D hD
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hD
    obtain ⟨s, hs, h⟩ := hH j
    exact ⟨(hi j).isOpen_range, _, mul_mem hS hs hs, kills_mul_self h (hf j).some (i j) (hi j)⟩
  -- the statement for a neighbourhood of `A`
  have key (V : SubMulAction G X) (hAV : A ≤ V) (hV : IsOpen (V : Set X)) :=
    CoverLocalization.localization (ρ := TopCat.ofHom (borelBaseProj G X)) (M := M) hS l hl
      (Volovikov.isOpenEmbedding_borelMap_subMulActionIncl V hV).isOpen_range fun z ↦ by
        obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
        by_cases hx : x ∈ A
        · exact Or.inl ⟨borelMk G e ⟨x, hAV hx⟩, by simp⟩
        · obtain ⟨j, hj⟩ := hcov ⟨x, hx⟩
          exact Or.inr ⟨_, (List.mem_ofFn' _ _).2 ⟨j, rfl⟩, borelMk G e ⟨⟨x, hx⟩, hj⟩, by simp [i]⟩
  refine ⟨fun n x hx ↦ ?_, fun n y ↦ ?_⟩
  · obtain ⟨V, hAV, hVt, hV, h⟩ := htaut.2 ⊤ le_top isOpen_univ n
      (borelCohomologyMap (Volovikov.subMulActionIncl ⊤) n x) (by
        rw [← ConcreteCategory.comp_apply, ← borelCohomologyMap_comp,
          subMulActionIncl_comp_inclOfLE]
        exact hx)
    rw [← ConcreteCategory.comp_apply, ← borelCohomologyMap_comp,
      subMulActionIncl_comp_inclOfLE] at h
    obtain ⟨s, hs, h'⟩ := (key V hAV hV).1 n x (borel_restrict_range_eq_zero M hV x h)
    exact ⟨s, hs, h' _ rfl⟩
  · obtain ⟨V, hAV, hV, z, rfl⟩ := htaut.1 n y
    let hV' := Volovikov.isOpenEmbedding_borelMap_subMulActionIncl V hV
    obtain ⟨t, ht, m, h, x, hx⟩ := (key V hAV hV).2 n
      (TopCat.singularCohomologyMap (TopCat.ofHom (rangeInv hV')) n z)
    subst h
    refine ⟨t, ht, x, ?_⟩
    let g : C(borelSpace G A, range (borelMap (Volovikov.subMulActionIncl V))) :=
      (rangeMap hV').comp (borelMap (subMulActionInclOfLE hAV))
    have hg : (ContinuousMap.subtypeVal _).comp g = borelMap (Volovikov.subMulActionIncl A) := by
      rw [← subMulActionIncl_comp_inclOfLE hAV, borelMap_comp]
      rfl
    have h1 : borelCohomologyMap (Volovikov.subMulActionIncl A) (t.1 + n) x =
        pull M (TopCat.ofHom g) _ (pull M (TopCat.ofHom (ContinuousMap.subtypeVal _)) _ x) := by
      refine Eq.trans ?_ (singularCohomologyMap_comp_apply M g _ x)
      exact congrArg (fun q ↦ TopCat.singularCohomologyMap (TopCat.ofHom q) _ x) hg.symm
    have h2 : pull M (TopCat.ofHom g) n
        (TopCat.singularCohomologyMap (TopCat.ofHom (rangeInv hV')) n z) =
          borelCohomologyMap (subMulActionInclOfLE hAV) n z := by
      refine (singularCohomologyMap_comp_apply M g (rangeInv hV') z).symm.trans ?_
      refine congrArg (fun q ↦ TopCat.singularCohomologyMap (TopCat.ofHom q) n z) ?_
      rw [← ContinuousMap.comp_assoc, rangeInv_comp_rangeMap]
      rfl
    rw [h1, hx, pull_absCup, h2]
    have h3 : TopCat.ofHom g ≫ over (TopCat.ofHom (borelBaseProj G X)) _ =
        TopCat.ofHom (borelBaseProj G A) := by
      refine congrArg TopCat.ofHom (Eq.trans ?_
        (borelBaseProj_comp_borelMap (Volovikov.subMulActionIncl A)))
      rw [← hg]
      rfl
    rw [h3]
    rfl

namespace OrbitCover

variable [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G]
  {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {A : SubMulAction G X}

/-- **The localization theorem for relative `G`-complexes and the family of a module theory.** The
relative complex `(X, A)` has finite dimension and finitely many isotropy groups of cells, and for
each of them some element of `S` annihilates `H*_G(G/H; M)`. -/
theorem annihilatorLocalization (K : RelGCWComplex G univ (A : Set X)) (hS : IsMultiplicative S)
    {d : ℕ} (hd : K.skeletonLT d = univ)
    (hfin : {H | ∃ n, ∃ j : K.cell n, K.isotropy n j = H}.Finite)
    (h : ∀ n (j : K.cell n), K.isotropy n j ∈ annihilatorFamily M S) :
    IsBorelLocalIso M S (Volovikov.subMulActionIncl A) := by
  classical
  let L := {H | ∃ n, ∃ j : K.cell n, K.isotropy n j = H}
  let : Fintype ↥L := hfin.fintype
  let e := (Fintype.equivFin (Fin d × ↥L)).symm
  choose W ho hf hc using layer K
  refine TopComb.annihilatorLocalization hS K.isClosed_base
    (isBorelTaut_of_cofibration M A K.isGCofibration) (fun i ↦ W (e i).1.val (e i).2.val)
    (fun i ↦ (e i).2.val) (fun i ↦ ho _ _) (fun x ↦ ?_) (fun i ↦ ?_) fun i ↦ hf _ _
  · obtain ⟨n, hn, j, hx⟩ := (K.mem_base_or_exists_mem_openCell
      (hd.symm.subset (mem_univ x.val))).resolve_left x.property
    let t : Fin d × ↥L := (⟨n, hn⟩, ⟨K.isotropy n j, n, j, rfl⟩)
    refine ⟨e.symm t, ?_⟩
    rw [Equiv.apply_symm_apply]
    exact hc n _ j rfl x hx
  · obtain ⟨n, j, he⟩ := (e i).2.property
    rw [← he]
    exact h n j

end OrbitCover

end TopComb
