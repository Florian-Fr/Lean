module

public import TopComb.Index.GenusBorel
public import TopComb.Index.GenusNeighborhood
public import TopComb.Index.RepresentationZeroGenus
public import TopComb.Cohomology.CyclicClassifyingSpace
public import TopComb.Cohomology.BorelLocalization

@[expose] public section

/-!
# Sharp genus bound for zeros of elementary abelian representations

Use any nonzero class in degree `L` of the classifying space,
rather than an auxiliary real representation of dimension `L`.
Its cup product with the characteristic classes of the representation
is nonzero, and vanishes over the whole domain if the zero set has genus
at most `L`. This argument works also for odd primes and odd `L`.
-/

noncomputable section
open Set CategoryTheory TauCeti AlgebraicTopology MonoidalCategory TopologicalSpace
open TopComb.Volovikov Module
namespace TopComb

/-- Singular cohomology with coefficients in `ZMod p`. -/
abbrev GenusCohomology (p : ℕ) (X : TopCat.{0}) [Fact p.Prime] (d : ℕ) :=
  X.singularCohomology (𝟙_ (ModuleCat.{0} (ZMod p))) (ZMod p)
    (𝟙_ (ModuleCat.{0} (ZMod p))) d

/-- Every degree of the cohomology of the classifying space of a nontrivial
elementary abelian group is nonzero. -/
theorem exists_nonzero_classifyingSpace_class {p : ℕ} [Fact p.Prime]
    {G : Type} [Group G] [Nontrivial G] (hcomm : ∀ g h : G, g * h = h * g)
    (hexp : ∀ g : G, g ^ p = 1) (i : ℕ) :
    ∃ a : GenusCohomology p (TopCat.of (classifyingSpace G)) i, a ≠ 0 := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨χ, hχ⟩ := exists_hom_ne_one_of_comm hcomm hexp hg
  have hχ' : χ ≠ 1 := by intro he; exact hχ (DFunLike.congr_fun he g)
  obtain ⟨ψ, hψ⟩ := exists_mulEquiv_prod_ker hcomm hexp χ hχ'
  let C := Multiplicative (ZMod p)
  let sec : C →* G := ψ.symm.toMonoidHom.comp (MonoidHom.inl C χ.ker)
  have hsec : χ.comp sec = MonoidHom.id C := by
    ext x
    change χ (ψ.symm (x, 1)) = x
    rw [← hψ, MulEquiv.apply_symm_apply]
  obtain ⟨e⟩ := nonempty_linearEquiv_classifyingSpace_singularCohomology_zmod p i
  let a : GenusCohomology p (TopCat.of (classifyingSpace C)) i := e.symm 1
  have ha : a ≠ 0 := by
    intro he
    have := congrArg e he
    simp [a] at this
  let b : GenusCohomology p (TopCat.of (classifyingSpace G)) i :=
    TopCat.singularCohomologyMap (TopCat.ofHom χ.classifyingSpaceMap) i a
  refine ⟨b, fun hb => ha ?_⟩
  have h := congrArg (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod p)))
    (k := ZMod p) (M := 𝟙_ (ModuleCat.{0} (ZMod p)))
    (TopCat.ofHom sec.classifyingSpaceMap) i) hb
  change TopCat.singularCohomologyMap (TopCat.ofHom sec.classifyingSpaceMap) i
    (TopCat.singularCohomologyMap (TopCat.ofHom χ.classifyingSpaceMap) i a) =
      TopCat.singularCohomologyMap (TopCat.ofHom sec.classifyingSpaceMap) i 0 at h
  rw [← singularCohomologyMap_ofHom_comp_apply, ← MonoidHom.classifyingSpaceMap_comp,
    hsec, MonoidHom.classifyingSpaceMap_id, TopCat.ofHom_id, TopCat.singularCohomologyMap_id] at h
  rw [map_zero] at h
  exact h

/-- A product of classes each regular for left cup multiplication is regular. -/
theorem cupProd_injective_left {p : ℕ} [Fact p.Prime] {X : TopCat.{0}}
    {d m : ℕ} (u : Fin m → GenusCohomology p X d)
    (hu : ∀ j q r (h : d + q = r),
      Function.Injective (X.singularCup (ZMod p) (λ_ (𝟙_ (ModuleCat.{0} (ZMod p)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod p)))).hom d q r h (u j)))
    (L r : ℕ) (hr : d * m + L = r) :
    Function.Injective (X.singularCup (ZMod p) (λ_ (𝟙_ (ModuleCat.{0} (ZMod p)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod p)))).hom
      (d * m) L r hr (cupProd X d m u)) := by
  induction m generalizing r with
  | zero =>
    obtain rfl : r = L := by simpa using hr.symm
    intro a b hab
    rw [cupProd_zero] at hab
    exact (X.singularCup_singularCohomologyZeroOne_left hr a).symm.trans
      (hab.trans (X.singularCup_singularCohomologyZeroOne_left hr b))
  | succ m ih =>
    intro a b hab
    have hh : d + (d * m + L) = r := by rw [Nat.mul_succ] at hr; omega
    rw [cupProd_succ,
      X.singularCup_assoc_unit (ZMod p) (by ring) hr rfl hh,
      X.singularCup_assoc_unit (ZMod p) (by ring) hr rfl hh] at hab
    exact ih (Fin.tail u) (fun j q r h => hu j.succ q r h) _ rfl (hu 0 _ _ _ hab)

/-- The pullback of a cup product vanishes on a space covered by two open
invariant sets on which the two factors vanish, respectively. -/
theorem borelPull_cup_eq_zero_of_cover {p : ℕ} [Fact p.Prime]
    {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {U V : SubMulAction G X} (hU : IsOpen (U : Set X)) (hV : IsOpen (V : Set X))
    (hcover : ∀ x : X, x ∈ U ∨ x ∈ V) {i j : ℕ}
    (a : GenusCohomology p (TopCat.of (classifyingSpace G)) i)
    (b : GenusCohomology p (TopCat.of (classifyingSpace G)) j)
    (ha : borelPull p G U i a = 0) (hb : borelPull p G V j b = 0) :
    borelPull p G X (i+j) ((TopCat.of (classifyingSpace G)).singularCup (ZMod p)
      (λ_ (𝟙_ (ModuleCat.{0} (ZMod p)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod p)))).hom i j (i+j) rfl a b) = 0 := by
  change TopCat.singularCohomologyMap (TopCat.ofHom (borelBaseProj G X)) (i+j)
    ((TopCat.of (classifyingSpace G)).singularCup (ZMod p) (λ_ (𝟙_ (ModuleCat.{0} (ZMod p)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod p)))).hom i j (i+j) rfl a b) = 0
  rw [← TopCat.singularCup_naturality]
  let A := Set.range (borelMap (subMulActionIncl U))
  let B := Set.range (borelMap (subMulActionIncl V))
  have hAB : A ∪ B = univ := by
    refine Set.eq_univ_of_forall fun z => ?_
    obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
    rcases hcover x with hx | hx
    · exact Or.inl ⟨borelMk G e ⟨x, hx⟩, by simp⟩
    · exact Or.inr ⟨borelMk G e ⟨x, hx⟩, by simp⟩
  apply singularCup_eq_zero_of_union (ModuleCat.of (ZMod p) (ZMod p))
    (isOpenEmbedding_borelMap_subMulActionIncl U hU).isOpen_range
    (isOpenEmbedding_borelMap_subMulActionIncl V hV).isOpen_range hAB rfl
  · apply singularCohomologyMap_subtypeVal_range_borelMap_eq_zero U hU
    rw [← singularCohomologyMap_ofHom_comp_apply, borelBaseProj_comp_borelMap]
    exact ha
  · apply singularCohomologyMap_subtypeVal_range_borelMap_eq_zero V hV
    rw [← singularCohomologyMap_ofHom_comp_apply, borelBaseProj_comp_borelMap]
    exact hb

/-- **Sharp genus of zeros** for a nontrivial finite elementary abelian group.
For an equivariant map into a fixed-vector-free real representation, the
genus of its zero set exceeds the surplus of the connectivity bound of the
domain over the representation dimension. -/
theorem not_genusLE_representationZeros_borel {p : ℕ} [Fact p.Prime]
    {G X V : Type} [Group G] [Fintype G] [Nontrivial G] [TopologicalSpace X]
    [MetrizableSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    (ρ : Representation ℝ G V) (hρ : ∀ v, (∀ g, ρ g v = v) → v = 0)
    {n L : ℕ} (hX : IsConnBelow n X) (hn : finrank ℝ V + L ≤ n) (hL : 0 < L)
    {f : X → V} (hf : Continuous f) (hfe : ∀ (g : G) (x : X), f (g • x) = ρ g (f x)) :
    ¬ GroupGenus.GenusLE G (representationZeros ρ f hfe) L := by
  classical
  let _ := metrizableSpaceMetric X
  intro hgen
  let Z := representationZeros ρ f hfe
  have hZ : IsClosed (Z : Set X) := isClosed_eq hf continuous_const
  obtain ⟨U, hUo, hZU, hUgen⟩ := GroupGenus.exists_open_genusLE_of_closed hZ hgen
  have : ContinuousConstSMul G U :=
    ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨a, ha⟩ := exists_nonzero_classifyingSpace_class hcomm hexp L
  obtain ⟨l, hl⟩ : ∃ l, L = l + 1 := ⟨L-1, by omega⟩
  have haU : borelPull p G U L a = 0 := GroupGenus.borelPull_eq_zero_of_genusLE (hl ▸ hUgen) (by omega) a
  let W : SubMulAction G X :=
    ⟨{x | f x ≠ 0}, fun g x hx => by
      intro h
      apply hx
      have h' : ρ g (f x) = 0 := (hfe g x).symm.trans h
      have he := congrArg (ρ g⁻¹) h'
      change (ρ g⁻¹ * ρ g) (f x) = (ρ g⁻¹) 0 at he
      rw [← map_mul, inv_mul_cancel, map_one, map_zero] at he
      exact he⟩
  have hWo : IsOpen (W : Set X) := isOpen_ne.preimage hf
  have hcover (x : X) : x ∈ W ∨ x ∈ U := by
    by_cases hx : f x = 0
    · exact Or.inr (hZU hx)
    · exact Or.inl hx
  have : Finite (G →* Multiplicative (ZMod p)) :=
    Finite.of_injective (fun χ : G →* Multiplicative (ZMod p) => (χ : G → _)) DFunLike.coe_injective
  have := Fintype.ofFinite (G →* Multiplicative (ZMod p))
  obtain ⟨m, χ, φ, hχ, hφ, hreal, hzero, hcount⟩ :=
    exists_charFamily ρ (fun g hg => exists_hom_ne_one_of_comm hcomm hexp hg) hρ ⊤
      (fun _ _ _ => Submodule.mem_top)
  rw [finrank_top] at hcount
  let d := periodicityDegree p
  obtain ⟨e, he⟩ := exists_injective_singularCup p
  let u : Fin m → GenusCohomology p (TopCat.of (classifyingSpace G)) d := fun i =>
    TopCat.singularCohomologyMap (TopCat.ofHom (χ i).classifyingSpaceMap) d e
  have : ContinuousConstSMul G W :=
    ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
  let ψ (i : Fin m) (x : W) := φ i (f x.1)
  have hψc (i : Fin m) : Continuous (ψ i) :=
    (φ i).continuous_of_finiteDimensional.comp (hf.comp continuous_subtype_val)
  have hψe (i : Fin m) (g : G) (x : W) :
      ψ i (g • x) = ζ p ^ (Multiplicative.toAdd (χ i g)).val * ψ i x := by
    change φ i (f (g • x.1)) = _
    rw [ζ_pow_val, hfe, hφ i]
  let O (i : Fin m) := nzSet (χ i) (ψ i) (hψe i)
  have hOo (i : Fin m) : IsOpen (O i : Set W) := isOpen_nzSet _ _ _ (hψc i)
  have hOc (x : W) : ∃ i, x ∈ O i := by
    by_contra! h
    apply x.2
    apply hzero (f x.1) Submodule.mem_top
    exact fun i => not_ne_iff.mp (h i)
  have hOu (i : Fin m) : borelPull p G (O i) d (u i) = 0 :=
    borel_nzSet_eq_zero (χ i) (ψ i) (hψe i) (hψc i) (fun h x => hreal h i _) e
  have hprodW := singularCohomologyMap_borelBaseProj_cupProd_eq_zero u O hOo hOc hOu
  let b := cupProd (TopCat.of (classifyingSpace G)) d m u
  have hreg := cupProd_injective_left u (fun i => injective_singularCup_classifyingSpaceMap
    hcomm hexp (χ i) (hχ i) e he) L _ rfl
  let c := (TopCat.of (classifyingSpace G)).singularCup (ZMod p)
    (λ_ (𝟙_ (ModuleCat.{0} (ZMod p)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod p)))).hom (d*m) L (d*m+L) rfl b a
  have hc : c ≠ 0 := by
    intro h0
    exact ha (hreg (h0.trans (map_zero _).symm))
  have hc0 := borelPull_cup_eq_zero_of_cover hWo hUo hcover b a hprodW haU
  have hdn : d * m + L ≤ n := by
    change m * d ≤ finrank ℝ V at hcount
    rw [Nat.mul_comm] at hcount
    omega
  exact hc ((injective_borelBaseProj_of_isConnBelow hX hdn (ZMod p)) (hc0.trans (map_zero _).symm))

end TopComb
