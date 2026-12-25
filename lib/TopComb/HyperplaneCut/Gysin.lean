module

public import TopComb.HyperplaneCut.NormalBundle

@[expose] public section

/-!
# The Gysin map of the configurations in one hyperplane

Let `P` be a pattern on a set `ι` with `r + 1 ≥ 2` elements and `W` a locally compact Hausdorff
space. The Thom class mod 2 of the normal bundle and excision give isomorphisms

`Hᵖ(P.Base W; 𝔽₂) ≅ Hᵖ⁺ʳ(P.Space (ℝ × W), not level; 𝔽₂)` (`shift`, `bijective_shift`),

and the composite with the map to `Hᵖ⁺ʳ(P.Space (ℝ × W); 𝔽₂)` is the Gysin map `gysin`. With the
restriction to the open set of the configurations that are not level it forms the exact sequence
`ker_restrict` and `ker_gysin`.

* `gysin_naturality`: the Gysin map commutes with the pullbacks along the maps for `P ≤ Q`;
* `gysin_transfer`: for the same relation it commutes with the transfers of these finite coverings.
-/

noncomputable section

open CategoryTheory Set TopCat Topology TauCeti

namespace TopComb.HyperplaneCut

namespace Pattern

open BorelDimension

variable {ι : Type} [Fintype ι] (P Q : Pattern ι) (W : Type) [TopologicalSpace W]
  {W' : Type} [TopologicalSpace W']

local notation "𝔽₂" => ModuleCat.of (ZMod 2) (ZMod 2)

/-- The cohomology with coefficients in `𝔽₂` of the space of configurations. -/
abbrev Coh {V V' : Type} [TopologicalSpace V] [TopologicalSpace V'] (s : C(V, V')) (n : ℕ) :
    ModuleCat.{0} (ZMod 2) :=
  (TopCat.of (P.Space s)).singularCohomology 𝔽₂ (ZMod 2) 𝔽₂ n

/-- The codimension of the set of the level configurations. -/
abbrev codim (ι : Type) [Fintype ι] : ℕ := Fintype.card ι - 1

/-! ### The Thom class -/

section Thom

variable [Nontrivial ι]

theorem codim_pos : 0 < codim ι := Nat.sub_pos_of_lt Fintype.one_lt_card

theorem exists_generator (ι : Type) [Fintype ι] [Nontrivial ι] :
    ∃ g : (TopPair.ofSubset (X := TopCat.of (ι → ℝ)) (nonconst ι)).singularCohomology
      𝔽₂ (ZMod 2) 𝔽₂ (codim ι), IsGenerator (k := ZMod 2) g := by
  classical
  exact exists_isGenerator_nonconst (Classical.arbitrary ι)
    (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm

variable [T2Space W] [LocallyCompactSpace W]

theorem existsUnique_thom : ∃! u : (P.normalPair W).singularCohomology 𝔽₂ (ZMod 2) 𝔽₂ (codim ι),
    IsThomClass (P.normalProj W) (P.notLevel ContinuousMap.snd) u := by
  obtain ⟨g, hg⟩ := exists_generator ι
  exact existsUnique_isThomClass hg (P.isLocalProduct_normal W) codim_pos

/-- The Thom class mod 2 of the normal bundle. -/
def thomClass : (P.normalPair W).singularCohomology 𝔽₂ (ZMod 2) 𝔽₂ (codim ι) :=
  (P.existsUnique_thom W).choose

theorem isThomClass_thomClass :
    IsThomClass (P.normalProj W) (P.notLevel ContinuousMap.snd) (P.thomClass W) :=
  (P.existsUnique_thom W).choose_spec.1

omit [Nontrivial ι] in
variable {P W} in
/-- The fibres of the normal bundle can be parametrized by configurations. -/
theorem isThomClass_iff {n : ℕ} {u : (P.normalPair W).singularCohomology 𝔽₂ (ZMod 2) 𝔽₂ n} :
    IsThomClass (P.normalProj W) (P.notLevel ContinuousMap.snd) u ↔
      ∀ y, TopPair.singularCohomologyMap (P.normalFiber y) n u ≠ 0 := by
  have key (y : P.Conf (ContinuousMap.id W)) :
      TopPair.singularCohomologyMap (P.normalFiber y) n u ≠ 0 ↔ TopPair.singularCohomologyMap
        (restrictPreimagePairMap (P.normalProj W) (P.notLevel ContinuousMap.snd)
          {P.proj _ y}) n u ≠ 0 := by
    have hq := (isQuotientCoveringMap_proj P (ContinuousMap.id W)).isLocalHomeomorph
    have hy := hq.apply_self_mem_localInverseAt_source (x := y)
    have h := singularCohomologyMap_fiber_ne_zero_iff
      (P.normalChart y subset_rfl (P.localSection y).open_source) ⟨_, hy⟩ u
    rwa [normalChart_fiber, show P.localSection y (P.proj _ y) = y from
      hq.localInverseAt_apply_self (x := y)] at h
  refine ⟨fun h y ↦ (key y).2 (h _), fun h b ↦ ?_⟩
  obtain ⟨y, rfl⟩ := proj_surjective _ b
  exact (key y).1 (h y)

variable {P W} in
theorem eq_thomClass {u : (P.normalPair W).singularCohomology 𝔽₂ (ZMod 2) 𝔽₂ (codim ι)}
    (hu : ∀ y, TopPair.singularCohomologyMap (P.normalFiber y) (codim ι) u ≠ 0) :
    u = P.thomClass W :=
  (P.existsUnique_thom W).choose_spec.2 u (isThomClass_iff.2 hu)

variable {P Q}

/-- **Naturality of the Thom class** in the pattern. -/
theorem levelMap_thomClass (h : P ≤ Q) :
    TopPair.singularCohomologyMap (levelMap h fun _ _ e ↦ e) (codim ι) (Q.thomClass W) =
      P.thomClass W := by
  refine eq_thomClass fun y ↦ ?_
  have hy : P.normalFiber y ≫ levelMap h (fun _ _ e ↦ e) =
      Q.normalFiber (confMap h (ContinuousMap.id W) (fun _ _ e ↦ e) y) :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ rfl
  rw [← TopPair.singularCohomologyMap_comp_apply, hy]
  exact isThomClass_iff.1 (Q.isThomClass_thomClass W) _

/-! ### The isomorphism with the cohomology of the pair -/

variable (P)

omit [Nontrivial ι] [LocallyCompactSpace W] in
theorem bijective_inclusion (n : ℕ) :
    Function.Bijective (TopPair.singularCohomologyMap (R := 𝔽₂) (k := ZMod 2) (M := 𝔽₂)
      (P.inclusion W) n) :=
  (ConcreteCategory.isIso_iff_bijective _).1 (P.isIso_inclusion W n)

/-- The restriction to the normal bundle as a linear equivalence. -/
def excisionEquiv (n : ℕ) : (P.ambientPair W).singularCohomology 𝔽₂ (ZMod 2) 𝔽₂ n ≃ₗ[ZMod 2]
    (P.normalPair W).singularCohomology 𝔽₂ (ZMod 2) 𝔽₂ n :=
  LinearEquiv.ofBijective (TopPair.singularCohomologyMap (P.inclusion W) n).hom
    (P.bijective_inclusion W n)

/-- The Thom isomorphism of the normal bundle. -/
def thomEquiv {p m : ℕ} (h : p + codim ι = m) : P.Coh (ContinuousMap.id W) p ≃ₗ[ZMod 2]
    (P.normalPair W).singularCohomology 𝔽₂ (ZMod 2) 𝔽₂ m :=
  LinearEquiv.ofBijective
    ((P.normalPair W).pullbackCup 𝔽₂ (P.normalProj W) (codim ι) p m h (P.thomClass W)) (by
      obtain ⟨g, hg⟩ := exists_generator ι
      exact (P.isThomClass_thomClass W).bijective_pullbackCup hg (P.isLocalProduct_normal W) h)

/-- **The isomorphism `Hᵖ(P.Base W) ≅ Hᵖ⁺ʳ(P.Space (ℝ × W), not level)`** given by the Thom class
and excision. -/
def shift {p m : ℕ} (h : p + codim ι = m) : P.Coh (ContinuousMap.id W) p ≃ₗ[ZMod 2]
    (P.ambientPair W).singularCohomology 𝔽₂ (ZMod 2) 𝔽₂ m :=
  (P.thomEquiv W h).trans (P.excisionEquiv W m).symm

theorem inclusion_shift {p m : ℕ} (h : p + codim ι = m) (a : P.Coh (ContinuousMap.id W) p) :
    TopPair.singularCohomologyMap (P.inclusion W) m (P.shift W h a) =
      (P.normalPair W).pullbackCup 𝔽₂ (P.normalProj W) (codim ι) p m h (P.thomClass W) a :=
  (P.excisionEquiv W m).apply_symm_apply _

/-- The cohomology of the pair vanishes below the codimension of the level configurations. -/
theorem subsingleton_ambientPair {m : ℕ} (hm : m < codim ι) :
    Subsingleton ((P.ambientPair W).singularCohomology 𝔽₂ (ZMod 2) 𝔽₂ m) := by
  obtain ⟨g, hg⟩ := exists_generator ι
  have := subsingleton_of_isLocalProduct hg (P.isLocalProduct_normal W) codim_pos hm
  exact (P.excisionEquiv W m).toEquiv.subsingleton

/-- **The Gysin map** `Hᵖ(P.Base W) → Hᵖ⁺ʳ(P.Space (ℝ × W))` of the level configurations. -/
def gysin {p m : ℕ} (h : p + codim ι = m) :
    P.Coh (ContinuousMap.id W) p →ₗ[ZMod 2] P.Coh (ContinuousMap.id (ℝ × W)) m :=
  ((P.ambientPair W).singularCohomologyπ 𝔽₂ (ZMod 2) 𝔽₂ m).hom ∘ₗ (P.shift W h).toLinearMap

theorem gysin_apply {p m : ℕ} (h : p + codim ι = m) (a : P.Coh (ContinuousMap.id W) p) :
    P.gysin W h a = (P.ambientPair W).singularCohomologyπ 𝔽₂ (ZMod 2) 𝔽₂ m (P.shift W h a) := rfl

/-! ### The exact sequence -/

private theorem ker_comp_eq_range_comp {A B C D : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D] [Module (ZMod 2) A] [Module (ZMod 2) B] [Module (ZMod 2) C]
    [Module (ZMod 2) D] (e : A ≃ₗ[ZMod 2] B) {f : B →ₗ[ZMod 2] C} {d : D →ₗ[ZMod 2] B}
    (h : LinearMap.range d = LinearMap.ker f) :
    LinearMap.ker (f ∘ₗ e.toLinearMap) = LinearMap.range (e.symm.toLinearMap ∘ₗ d) := by
  rw [LinearMap.ker_comp, LinearMap.range_comp, h]
  exact Submodule.comap_equiv_eq_map_symm e _

omit [Fintype ι] [Nontrivial ι] [T2Space W] [LocallyCompactSpace W] in
/-- The cohomology of the set of the configurations that are not level. -/
abbrev CohNotLevel (n : ℕ) : ModuleCat.{0} (ZMod 2) :=
  (TopCat.of ↥(P.notLevel (ContinuousMap.id (ℝ × W)))).singularCohomology 𝔽₂ (ZMod 2) 𝔽₂ n

/-- The restriction to the configurations that are not level. -/
def restrict (n : ℕ) : P.Coh (ContinuousMap.id (ℝ × W)) n →ₗ[ZMod 2] P.CohNotLevel W n :=
  (TopCat.singularCohomologyMap (P.ambientPair W).map n).hom

/-- The connecting map of the Gysin sequence. -/
def residue {n p m : ℕ} (h : p + codim ι = m) (hn : n + 1 = m) :
    P.CohNotLevel W n →ₗ[ZMod 2] P.Coh (ContinuousMap.id W) p :=
  (P.shift W h).symm.toLinearMap ∘ₗ
    ((P.ambientPair W).singularCohomologyδ 𝔽₂ (ZMod 2) 𝔽₂ n m hn).hom

/-- Exactness of the Gysin sequence at the cohomology of the space of configurations. -/
theorem ker_restrict {p m : ℕ} (h : p + codim ι = m) :
    LinearMap.ker (P.restrict W m) = LinearMap.range (P.gysin W h) := by
  have hex := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1
    ((P.ambientPair W).singularCohomology_exact_space 𝔽₂ (ZMod 2) 𝔽₂ m)
  exact hex.symm.trans (LinearEquiv.range_comp (P.shift W h)
    ((P.ambientPair W).singularCohomologyπ 𝔽₂ (ZMod 2) 𝔽₂ m).hom).symm

/-- Exactness of the Gysin sequence at the cohomology of the configurations of `W`. -/
theorem ker_gysin {n p m : ℕ} (h : p + codim ι = m) (hn : n + 1 = m) :
    LinearMap.ker (P.gysin W h) = LinearMap.range (P.residue W h hn) := by
  have hex := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1
    ((P.ambientPair W).singularCohomology_exact_relative 𝔽₂ (ZMod 2) 𝔽₂ n m hn)
  exact ker_comp_eq_range_comp (P.shift W h) hex

/-- Exactness of the Gysin sequence at the cohomology of the configurations that are not level. -/
theorem ker_residue {n p m : ℕ} (h : p + codim ι = m) (hn : n + 1 = m) :
    LinearMap.ker (P.residue W h hn) = LinearMap.range (P.restrict W n) := by
  have hex := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1
    ((P.ambientPair W).singularCohomology_exact_subspace 𝔽₂ (ZMod 2) 𝔽₂ n m hn)
  refine Eq.trans ?_ hex.symm
  rw [residue]
  exact LinearMap.ker_comp_of_ker_eq_bot _ (P.shift W h).symm.ker

/-- Below the codimension of the level configurations the restriction is injective. -/
theorem restrict_injective {m : ℕ} (hm : m < codim ι) :
    Function.Injective (P.restrict W m) := by
  have := P.subsingleton_ambientPair W hm
  have hex := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1
    ((P.ambientPair W).singularCohomology_exact_space 𝔽₂ (ZMod 2) 𝔽₂ m)
  refine LinearMap.ker_eq_bot.1 (hex.symm.trans ?_)
  exact LinearMap.range_eq_bot.2 (LinearMap.ext fun x ↦ by
    rw [Subsingleton.elim x 0, map_zero, map_zero])

/-! ### Naturality in the pattern -/

variable {P}

omit [Fintype ι] [Nontrivial ι] [T2Space W] [LocallyCompactSpace W] in
theorem normalProj_naturality (h : P ≤ Q) :
    TopPair.Hom.fst (levelMap h (s := (ContinuousMap.snd : C(ℝ × W, W))) fun _ _ e ↦ e) ≫
        Q.normalProj W =
      P.normalProj W ≫ ofHom (spaceMap h (ContinuousMap.id W) fun _ _ e ↦ e) := by
  rw [levelMap_fst]
  exact TopCat.ext fun z ↦ by
    obtain ⟨x, rfl⟩ := proj_surjective _ z
    rfl

omit [Fintype ι] [Nontrivial ι] [T2Space W] [LocallyCompactSpace W] in
theorem inclusion_naturality (h : P ≤ Q) :
    P.inclusion W ≫ levelMap h (s := ContinuousMap.id (ℝ × W)) (fun _ _ e ↦ e) =
      levelMap h (s := (ContinuousMap.snd : C(ℝ × W, W))) (fun _ _ e ↦ e) ≫ Q.inclusion W :=
  TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (TopCat.ext fun z ↦ by
    obtain ⟨x, rfl⟩ := proj_surjective _ z
    rfl)

/-- The isomorphism `shift` commutes with the pullbacks along the maps for `P ≤ Q`. -/
theorem shift_naturality (h : P ≤ Q) {p m : ℕ} (hm : p + codim ι = m)
    (a : Q.Coh (ContinuousMap.id W) p) :
    TopPair.singularCohomologyMap (levelMap h fun _ _ e ↦ e) m (Q.shift W hm a) =
      P.shift W hm (TopCat.singularCohomologyMap
        (ofHom (spaceMap h (ContinuousMap.id W) fun _ _ e ↦ e)) p a) := by
  refine (P.bijective_inclusion W m).1 ?_
  rw [inclusion_shift, ← TopPair.singularCohomologyMap_comp_apply, inclusion_naturality,
    TopPair.singularCohomologyMap_comp_apply, inclusion_shift, ← levelMap_thomClass W h]
  exact (TopPair.pullbackCup_naturality _ _ _ _ (normalProj_naturality W h) hm _ a).symm

/-- **The Gysin map commutes with the pullbacks** along the maps for `P ≤ Q`. -/
theorem gysin_naturality (h : P ≤ Q) {p m : ℕ} (hm : p + codim ι = m)
    (a : Q.Coh (ContinuousMap.id W) p) :
    TopCat.singularCohomologyMap (ofHom (spaceMap h (ContinuousMap.id (ℝ × W)) fun _ _ e ↦ e)) m
        (Q.gysin W hm a) =
      P.gysin W hm (TopCat.singularCohomologyMap
        (ofHom (spaceMap h (ContinuousMap.id W) fun _ _ e ↦ e)) p a) := by
  rw [gysin_apply, gysin_apply, ← shift_naturality W h hm a]
  have e := ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_naturality
    (R := 𝔽₂) (k := ZMod 2) (M := 𝔽₂) (levelMap h (s := ContinuousMap.id (ℝ × W)) fun _ _ e ↦ e) m)
    (Q.shift W hm a)
  rw [levelMap_fst] at e
  exact e

end Thom

/-! ### Transfers -/

section Transfer

variable {P Q} {V V' : Type} [TopologicalSpace V] [TopologicalSpace V'] [T2Space V]
  [LocallyCompactSpace V] [T2Space V']

/-- The transfer of the finite covering `P.Space s → Q.Space s` for `P ≤ Q` with the same
relation. -/
def transfer (h : P ≤ Q) (hr : ∀ i j, P.rel i j → Q.rel i j) (s : C(V, V')) (n : ℕ) :
    P.Coh s n ⟶ Q.Coh s n :=
  coveringTransfer 𝔽₂ 𝔽₂ (p := ofHom (spaceMap h (ContinuousMap.id V) fun _ _ e ↦ e))
    (isCoveringMap_spaceMap h hr) (finite_spaceMap h hr) n

variable [T2Space W] [LocallyCompactSpace W]

theorem isFinitePairCovering_levelMap [T2Space W'] (h : P ≤ Q)
    (hr : ∀ i j, P.rel i j → Q.rel i j) (s : C(ℝ × W, W')) :
    IsFinitePairCovering (levelMap h (s := s) (s' := s) fun _ _ e ↦ e) :=
  isFinitePairCovering_ofSubsetMap (isCoveringMap_spaceMap h hr) (finite_spaceMap h hr) fun z ↦ by
    obtain ⟨x, rfl⟩ := proj_surjective s z
    exact Iff.rfl

variable [Nontrivial ι]

/-- The isomorphism `shift` commutes with the transfers. -/
theorem shift_transfer (h : P ≤ Q) (hr : ∀ i j, P.rel i j → Q.rel i j) {p m : ℕ}
    (hm : p + codim ι = m) (a : P.Coh (ContinuousMap.id W) p) :
    (isFinitePairCovering_levelMap W h hr (ContinuousMap.id (ℝ × W))).transfer 𝔽₂ 𝔽₂ m
        (P.shift W hm a) = Q.shift W hm (transfer h hr (ContinuousMap.id W) p a) := by
  have hN := isFinitePairCovering_levelMap W h hr (ContinuousMap.snd : C(ℝ × W, W))
  refine (Q.bijective_inclusion W m).1 ?_
  rw [inclusion_shift]
  refine (hN.transfer_naturality 𝔽₂ 𝔽₂ _ (inclusion_naturality W h) (fun b ↦ ?_) m _).symm.trans ?_
  · rw [levelMap_fst, levelMap_fst, inclusion_fst, inclusion_fst]
    exact bijOn_spaceMap h (ContinuousMap.id _) (snd_eq_of_id_eq W) hr b
  · rw [inclusion_shift, ← levelMap_thomClass W h]
    refine hN.transfer_pullbackCup (q := ofHom (spaceMap h (ContinuousMap.id W) fun _ _ e ↦ e))
      (isCoveringMap_spaceMap h hr) (finite_spaceMap h hr) (normalProj_naturality W h).symm
      (fun b ↦ ?_) hm _ a
    rw [levelMap_fst]
    exact bijOn_spaceMap h ContinuousMap.snd (fun _ _ e ↦ e) hr b

omit [Fintype ι] [T2Space W] [LocallyCompactSpace W] [Nontrivial ι] in
private theorem coveringTransfer_congr {E B : TopCat.{0}} {p p' : E ⟶ B} (e : p = p')
    (hp : IsCoveringMap p) (hf : ∀ b, Finite ↥(p ⁻¹' {b})) (hp' : IsCoveringMap p')
    (hf' : ∀ b, Finite ↥(p' ⁻¹' {b})) (n : ℕ) :
    coveringTransfer 𝔽₂ 𝔽₂ hp hf n = coveringTransfer 𝔽₂ 𝔽₂ hp' hf' n := by
  subst e
  rfl

/-- **The Gysin map commutes with the transfers.** -/
theorem gysin_transfer (h : P ≤ Q) (hr : ∀ i j, P.rel i j → Q.rel i j) {p m : ℕ}
    (hm : p + codim ι = m) (a : P.Coh (ContinuousMap.id W) p) :
    Q.gysin W hm (transfer h hr (ContinuousMap.id W) p a) =
      transfer h hr (ContinuousMap.id (ℝ × W)) m (P.gysin W hm a) := by
  rw [gysin_apply, gysin_apply, ← shift_transfer W h hr hm a]
  have hE := isFinitePairCovering_levelMap W h hr (ContinuousMap.id (ℝ × W))
  exact (hE.singularCohomologyπ_transfer 𝔽₂ 𝔽₂ m _).trans
    (ConcreteCategory.congr_hom (coveringTransfer_congr (levelMap_fst h _) hE.fst hE.finite
      (isCoveringMap_spaceMap h hr) (finite_spaceMap h hr) m) _)

end Transfer

end Pattern

end TopComb.HyperplaneCut
