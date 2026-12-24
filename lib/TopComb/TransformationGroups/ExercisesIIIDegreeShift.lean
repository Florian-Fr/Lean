module

public import TopComb.TransformationGroups.ExercisesIIIGermComplex
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Free actions on spaces with one cohomology group in positive degrees

For Exercise III.11 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), p. 168. Let the finite group `G` act freely on the connected compact Hausdorff space
`X`, let `n > 0`, and suppose that `Ȟⁱ(X; M) = 0` for `0 < i ≠ n` and `Ȟⁱ(X/G; M) = 0` for `i > n`.
Then `Hʲ(G; Ȟⁿ(X; M)) ≅ Hʲ⁺ⁿ⁺¹(G; M)` for `j > 0`, with the action of `G` on `Ȟⁿ(X; M)` as
coefficients: `Cech.nonempty_groupCohomology_cohomologyRep_linearEquiv`. The proof is dimension
shifting (`GroupCohomology.nonempty_groupCohomology_linearEquiv_of_complex`) along the complex of
germs of cochains (`Cech.IsEquivariantFamily.germD`).

* `Cech.IsEquivariantFamily.exists_constCochain_eq`: `0`-cocycles are constant for connected `X`;
* `Cech.IsEquivariantFamily.IsGermClass.germRep`: the action on germs induces the action on
  `Ȟᵠ(X; M)`.
-/

@[expose] public section

noncomputable section

open Set Finset Finsupp CategoryTheory Limits AbstractSimplicialComplex PreAbstractSimplicialComplex
open TopComb.Smith MulAction TauCeti
open scoped Pointwise

namespace TopComb.Cech

attribute [local instance 2000] ModuleCat.instLinear ModuleCat.isModule

variable {G : Type} [Group G] {X : Type} [TopologicalSpace X] [MulAction G X]

/-- The linear maps on a free module which are constant on the basis. -/
def constLinearMap (R α : Type*) {N : Type*} [CommRing R] [AddCommGroup N] [Module R N] :
    N →ₗ[R] (α →₀ R) →ₗ[R] N where
  toFun a := Finsupp.linearCombination R fun _ => a
  map_add' a b := by ext; simp
  map_smul' r a := by ext; simp

theorem constLinearMap_single {R α N : Type*} [CommRing R] [AddCommGroup N] [Module R N] (a : N)
    (c : α) : constLinearMap R α a (single c 1) = a :=
  (Finsupp.linearCombination_single ..).trans (one_smul _ _)

namespace IsEquivariantFamily

variable [LinearOrder X] {J : Type*} [Preorder J] {W : J → X → Set X}
  (hW : IsEquivariantFamily G W) (M : ModuleCat.{0} ℤ)

/-- The constant `0`-cochains. -/
def constCochain (j : J) (a : M) : hW.Cochain M j 0 :=
  constLinearMap ℤ _ a

omit [LinearOrder X] in
theorem constCochain_single (j : J) (a : M) (c : RelCell (hW.nerve j) ⊥ 0) :
    hW.constCochain M j a (single c 1) = a :=
  constLinearMap_single a c

variable {M} in
omit [LinearOrder X] in
/-- Cochains agree if they agree on the cells. -/
theorem cochain_ext {j : J} {q : ℕ} {f g : hW.Cochain M j q}
    (h : ∀ c, f (single c 1) = g (single c 1)) : f = g :=
  Finsupp.lhom_ext' fun c => LinearMap.ext_ring (h c)

/-- The vertices of the nerve as cells. -/
def vertexCell (j : J) (x : X) : RelCell (hW.nerve j) ⊥ 0 :=
  ⟨RealizationCell.vertex _ x, notMem_bot _⟩

omit [LinearOrder X] in
theorem exists_vertexCell_eq {j : J} (c : RelCell (hW.nerve j) ⊥ 0) :
    ∃ x, hW.vertexCell j x = c := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 c.cell.2
  exact ⟨x, RelCell.ext (RealizationCell.ext
    ((RealizationCell.vertex_val (hW.nerve j) x).trans hx.symm))⟩

/-- The coboundary of a `0`-cochain on an edge. -/
theorem comp_boundary_single {j : J} (f : hW.Cochain M j 0) (c : RelCell (hW.nerve j) ⊥ 1) :
    f (RelChain.boundary ℤ 0 (single c 1)) =
      f (single ⟨c.cell.face 0, notMem_bot _⟩ 1) - f (single ⟨c.cell.face 1, notMem_bot _⟩ 1) := by
  rw [RelChain.boundary_single, map_sum, Fin.sum_univ_two,
    RelChain.proj_single_of_notMem (notMem_bot _), RelChain.proj_single_of_notMem (notMem_bot _)]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, map_neg]
  abel

/-- **For connected `X` the `0`-cocycles are constant.** -/
theorem exists_constCochain_eq [PreconnectedSpace X] [Nonempty X] {j : J} (f : hW.Cochain M j 0)
    (hf : f ∘ₗ RelChain.boundary ℤ 0 = 0) : ∃ a, f = hW.constCochain M j a := by
  let F (x : X) : M := f (single (hW.vertexCell j x) 1)
  -- the values on the vertices of an edge agree
  have hlt (x y : X) (hxy : x < y) (h : (W j x ∩ W j y).Nonempty) : F x = F y := by
    have hne : x ≠ y := hxy.ne
    obtain ⟨z, hzx, hzy⟩ := h
    have hface : ({x, y} : Finset X) ∈ hW.nerve j := by
      refine ⟨⟨x, by simp⟩, z, mem_iInter₂.2 fun w hw => ?_⟩
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact hzx
      · rw [Finset.mem_singleton.1 hw]
        exact hzy
    let c : RelCell (hW.nerve j) ⊥ 1 :=
      ⟨⟨⟨{x, y}, hface⟩, Finset.card_pair hne⟩, notMem_bot _⟩
    have hmem (i : Fin 2) : c.cell.vertexEmbedding i = x ∨ c.cell.vertexEmbedding i = y := by
      have h1 : c.cell.vertexEmbedding i ∈ ({x, y} : Finset X) := c.cell.vertexEmbedding_mem i
      simpa using h1
    have h01 : c.cell.vertexEmbedding 0 < c.cell.vertexEmbedding 1 :=
      c.cell.strictMono_vertexEmbedding Fin.zero_lt_one
    have h0 : c.cell.vertexEmbedding 0 = x := by
      rcases hmem 0 with h | h
      · exact h
      · rcases hmem 1 with h' | h' <;> rw [h, h'] at h01
        · exact (lt_asymm h01 hxy).elim
        · exact (lt_irrefl _ h01).elim
    have h1 : c.cell.vertexEmbedding 1 = y := by
      rcases hmem 1 with h | h
      · rw [h0, h] at h01
        exact (lt_irrefl _ h01).elim
      · exact h
    have e0 : (⟨c.cell.face 0, notMem_bot _⟩ : RelCell (hW.nerve j) ⊥ 0) = hW.vertexCell j y := by
      refine RelCell.ext (RealizationCell.ext (Eq.trans ?_
        (RealizationCell.vertex_val (hW.nerve j) y).symm))
      rw [RealizationCell.face_val, h0]
      exact Finset.erase_insert (by simpa using hne)
    have e1 : (⟨c.cell.face 1, notMem_bot _⟩ : RelCell (hW.nerve j) ⊥ 0) = hW.vertexCell j x := by
      refine RelCell.ext (RealizationCell.ext (Eq.trans ?_
        (RealizationCell.vertex_val (hW.nerve j) x).symm))
      rw [RealizationCell.face_val, h1]
      change ({x, y} : Finset X).erase y = {x}
      rw [Finset.pair_comm]
      exact Finset.erase_insert (by simpa using hne.symm)
    have h2 := (hW.comp_boundary_single M f c).symm.trans (LinearMap.congr_fun hf (single c 1))
    rw [e0, e1] at h2
    exact (sub_eq_zero.1 h2).symm
  have hF (x y : X) (h : (W j x ∩ W j y).Nonempty) : F x = F y := by
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · exact hlt x y hxy h
    · rfl
    · exact (hlt y x hxy (inter_comm (W j x) _ ▸ h)).symm
  -- the values are locally constant
  choose v hv using hW.exists_mem j
  have hloc : IsLocallyConstant fun y => F (v y) := by
    refine (IsLocallyConstant.iff_exists_open _).2 fun y =>
      ⟨W j (v y), hW.isOpen j _, hv y, fun z hz => ?_⟩
    exact hF _ _ ⟨z, hv z, hz⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨F (v x₀), hW.cochain_ext fun c => ?_⟩
  obtain ⟨x, rfl⟩ := hW.exists_vertexCell_eq c
  obtain ⟨y, hy⟩ := hW.nonempty j x
  have h1 : F x = F (v x₀) :=
    (hF x (v y) ⟨y, hy, hv y⟩).trans (hloc.apply_eq_of_preconnectedSpace y x₀)
  rw [constCochain_single, ← h1]

variable [IsDirectedOrder J] {j₀ : J} (h₀ : ∀ j, j₀ ≤ j)

/-- The constant germs. -/
def constGerm : M →ₗ[ℤ] hW.Germ M h₀ 0 where
  toFun a := hW.germ (hW.constCochain M j₀ a)
  map_add' a b := congrArg (hW.nullCochain M h₀ 0).mkQ (map_add (constLinearMap ℤ _) a b)
  map_smul' r a := by
    let φ : M →+ hW.Germ M h₀ 0 := AddMonoidHom.mk' (fun a => hW.germ (hW.constCochain M j₀ a))
      fun a b => congrArg (hW.nullCochain M h₀ 0).mkQ (map_add (constLinearMap ℤ _) a b)
    exact (congrArg φ (int_smul_eq_zsmul _ r a)).trans
      ((map_zsmul φ r a).trans (int_smul_eq_zsmul _ r (φ a)).symm)

theorem constGerm_apply (a : M) :
    hW.constGerm M h₀ a = hW.germ (hW.constCochain M j₀ a) :=
  rfl

theorem injective_constGerm [Nonempty X] : Function.Injective (hW.constGerm M h₀) := by
  intro a b h
  obtain ⟨j, hj⟩ := (hW.germ_eq_iff M h₀).1 h
  obtain ⟨x⟩ := ‹Nonempty X›
  have h1 := LinearMap.congr_fun hj (single (hW.vertexCell j x) 1)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, res_single, constCochain_single,
    constCochain_single] at h1
  exact h1

theorem germD_constGerm (a : M) : hW.germD M h₀ 0 (hW.constGerm M h₀ a) = 0 := by
  have h : hW.constCochain M j₀ a ∘ₗ RelChain.boundary ℤ 0 = 0 := hW.cochain_ext fun c => by
    rw [LinearMap.comp_apply, comp_boundary_single, constCochain_single, constCochain_single,
      sub_self]
    rfl
  exact (congrArg (hW.nullCochain M h₀ 1).mkQ h).trans (map_zero _)

theorem exists_constGerm_eq [PreconnectedSpace X] [Nonempty X] (x : hW.Germ M h₀ 0)
    (hx : hW.germD M h₀ 0 x = 0) : ∃ a, hW.constGerm M h₀ a = x := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨j, hj⟩ := (hW.germD_germ_eq_zero_iff M h₀).1 hx
  obtain ⟨a, ha⟩ := hW.exists_constCochain_eq M _ hj
  refine ⟨a, (hW.germ_eq_iff M h₀).2 ⟨j, (hW.cochain_ext fun c => ?_).trans ha.symm⟩⟩
  rw [LinearMap.comp_apply, res_single, constCochain_single, constCochain_single]

section Action

variable [LinearOrder (orbitRel.Quotient G X)] [IsOrbitOrder G X]

theorem germRep_constGerm (g : G) (a : M) :
    hW.germRep M h₀ 0 g (hW.constGerm M h₀ a) = hW.constGerm M h₀ a := by
  refine congrArg (hW.nullCochain M h₀ 0).mkQ (hW.cochain_ext fun c => ?_)
  refine (congrArg (hW.constCochain M j₀ a) (hW.chainRep_single' g⁻¹ c 1)).trans ?_
  rw [constCochain_single, constCochain_single]

variable {hW M h₀} in
/-- **The action on germs induces the action on cohomology.** -/
theorem IsGermClass.germRep [ContinuousConstSMul G X] {q : ℕ} {x : hW.Germ M h₀ q}
    {c : cohomology PUnit.{1} X ∅ M q} (hx : IsGermClass hW M h₀ x c)
    (hA : ∀ g : G, g • (∅ : Set X) ⊆ ∅) (g : G) :
    IsGermClass hW M h₀ (hW.germRep M h₀ q g x) (cohomologyRep M q hA g c) := by
  obtain ⟨j, f, rfl, hc⟩ := hx
  refine ⟨j, f ∘ₗ chainRep ℤ q g⁻¹, rfl, ?_⟩
  have h1 := hc.comp notMem_bot (g := fun x : X => g⁻¹ • x) (continuous_const_smul g⁻¹)
    (p := fun x => g⁻¹ • x) fun i y hy => by
      change g⁻¹ • y ∈ W j (g⁻¹ • i)
      rw [hW.smul]
      exact smul_mem_smul_set hy
  have h2 : (f ∘ₗ chainRep ℤ q g⁻¹) ∘ₗ hW.res (h₀ j) q =
      (f ∘ₗ hW.res (h₀ j) q) ∘ₗ chainRep ℤ q g⁻¹ := by
    rw [LinearMap.comp_assoc, hW.chainRep_comp_res, LinearMap.comp_assoc]
  rw [h2]
  exact h1

/-- The modules of germs, as representations. -/
abbrev germModule (q : ℕ) : Rep.{0} ℤ G := Rep.of (hW.germRep M h₀ q)

/-- The complex of germs, in the category of representations. -/
def germHom (q : ℕ) : hW.germModule M h₀ q ⟶ hW.germModule M h₀ (q + 1) :=
  Rep.ofHom ⟨hW.germD M h₀ q, fun g => LinearMap.ext fun x => hW.germD_germRep M h₀ g x⟩

/-- The inclusion of the constants, in the category of representations. -/
def constHom : Rep.trivial ℤ G M ⟶ hW.germModule M h₀ 0 :=
  Rep.ofHom ⟨hW.constGerm M h₀, fun g => LinearMap.ext fun a =>
    (hW.germRep_constGerm M h₀ g a).symm⟩

/-- The projection of the cocycles of germs on the cohomology. -/
def classHom [ContinuousConstSMul G X] (hA : ∀ g : G, g • (∅ : Set X) ⊆ ∅) (m : ℕ) :
    GroupCohomology.cocycles (hW.germHom M h₀) (m + 1) ⟶
      Rep.of (cohomologyRep M (m + 1) hA) :=
  let c (z : GroupCohomology.cocycles (hW.germHom M h₀) (m + 1)) :
      ∃ c, IsGermClass hW M h₀ z.1 c := hW.exists_isGermClass M h₀ z.1 z.2
  Rep.ofHom
    { toFun := fun z => (c z).choose
      map_add' := fun z w => (c (z + w)).choose_spec.unique
        ((c z).choose_spec.add (c w).choose_spec)
      map_smul' := fun r z => by
        let φ : GroupCohomology.cocycles (hW.germHom M h₀) (m + 1) →+
            cohomology PUnit.{1} X ∅ M (m + 1) :=
          AddMonoidHom.mk' (fun z => (c z).choose) fun z w => (c (z + w)).choose_spec.unique
            ((c z).choose_spec.add (c w).choose_spec)
        exact (congrArg φ (int_smul_eq_zsmul _ r z)).trans
          ((map_zsmul φ r z).trans (int_smul_eq_zsmul _ r (φ z)).symm)
      isIntertwining' := fun g => LinearMap.ext fun z =>
        (c _).choose_spec.unique ((c z).choose_spec.germRep hA g) }

theorem classHom_spec [ContinuousConstSMul G X] (hA : ∀ g : G, g • (∅ : Set X) ⊆ ∅) (m : ℕ)
    (z : GroupCohomology.cocycles (hW.germHom M h₀) (m + 1)) :
    IsGermClass hW M h₀ z.1 ((hW.classHom M h₀ hA m).hom z) :=
  (hW.exists_isGermClass M h₀ z.1 z.2).choose_spec

end Action

end IsEquivariantFamily

/-- **Dimension shifting for free actions**: if the finite group `G` acts freely on the connected
compact Hausdorff space `X`, `Ȟⁱ(X; M) = 0` for `0 < i ≠ n` and `Ȟⁱ(X/G; M) = 0` for `i > n`, where
`n > 0`, then `Hʲ(G; Ȟⁿ(X; M)) ≅ Hʲ⁺ⁿ⁺¹(G; M)` for `j > 0`. -/
theorem nonempty_groupCohomology_cohomologyRep_linearEquiv [Finite G] [T2Space X] [CompactSpace X]
    [ContinuousConstSMul G X] [PreconnectedSpace X] [Nonempty X]
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) (M : ModuleCat.{0} ℤ) (m : ℕ)
    (hX : ∀ i, 0 < i → i ≠ m + 1 → Subsingleton (cohomology PUnit.{1} X ∅ M i))
    (hY : ∀ i, m + 1 < i → Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient G X) ∅ M i))
    (hA : ∀ g : G, g • (∅ : Set X) ⊆ ∅) (j : ℕ) :
    Nonempty (groupCohomology (Rep.of (cohomologyRep M (m + 1) hA)) (j + 1) ≃ₗ[ℤ]
      groupCohomology (Rep.trivial ℤ G M) (j + 1 + (m + 1) + 1)) := by
  have : Fintype G := Fintype.ofFinite G
  let _ : LinearOrder (orbitRel.Quotient G X) := orbitQuotientLinearOrder G X
  let _ : LinearOrder X := orbitLinearOrder G X
  have : IsOrbitOrder G X := isOrbitOrder_orbitLinearOrder G X
  obtain ⟨J, _, _, j₀, W, h₀, hW⟩ := exists_isEquivariantFamily (G := G) hfree
  refine GroupCohomology.nonempty_groupCohomology_linearEquiv_of_complex (hW.germHom M h₀)
    (fun q => GroupCohomology.comp_eq_zero_of_forall _ _ (hW.germD_germD M h₀ q))
    (hW.isZero_groupCohomology_germRep M h₀ hfree) (hW.constHom M h₀)
    (hW.injective_constGerm M h₀)
    (GroupCohomology.comp_eq_zero_of_forall _ _ (hW.germD_constGerm M h₀))
    (hW.exists_constGerm_eq M h₀) m (fun i hi x hx => ?_) (fun q hq x hx => ?_)
    (fun q hq x hxG hx => ?_) (hW.classHom M h₀ hA m) (fun c => ?_) (fun z => ?_) j
  · have := hX (i + 1) (Nat.succ_pos i) (by omega)
    exact hW.exists_germD_eq M h₀ x hx
  · have := hX (q + 1) (Nat.succ_pos q) (by omega)
    exact hW.exists_germD_eq M h₀ x hx
  · have := hY (q + 1) (by omega)
    exact hW.exists_germD_eq_of_mem_invariants M h₀ x hxG hx
  · obtain ⟨x, hx, hc⟩ := hW.exists_isGermClass_eq M h₀ c
    exact ⟨⟨x, hx⟩, (hW.classHom_spec M h₀ hA m ⟨x, hx⟩).unique hc⟩
  · exact (hW.classHom_spec M h₀ hA m z).eq_zero_iff

end TopComb.Cech
