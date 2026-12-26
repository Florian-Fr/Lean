module

public import TopComb.GromovHyperbolic.Invariance
public import TopComb.GromovHyperbolic.WeightedTrees
public import TopComb.QuasiIsometries.FiniteIndex
public import TopComb.QuasiIsometries.FreeGroups
public import PaperLib.GroupTheory.GeometricGroupTheory.MilnorSchwarz
public import Mathlib.GroupTheory.PresentedGroup
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Hyperbolic groups

A group `G` is **hyperbolic** if it has a finite generating set `S` such that `G`, with the word
metric of `S`, is a Gromov hyperbolic space (`IsHyperbolicGroup G`). The word metric is the distance
of `Group.WithWordDist S`; this space is the set of vertices of the Cayley graph, and its
Gromov–Hausdorff distance to the graph is finite.

## Main results

* `isHyperbolicGroup_iff_isGromovHyperbolic`, `isHyperbolicGroup_iff_forall`: **the property does
  not depend on the finite generating set.**
* `isHyperbolicGroup_iff_of_isQuasiIsometric`: it is invariant under quasi-isometries of finitely
  generated groups; `isHyperbolicGroup_iff_of_monoidHom`: under homomorphisms with finite kernel and
  image of finite index; `isHyperbolicGroup_prod_iff`: `G × F` with `F` finite.
* `isHyperbolicGroup_of_orbit`: a group that acts by isometries on a hyperbolic length space, such
  that an orbit is a net and only finitely many elements move a point by a bounded distance, is
  hyperbolic (by the lemma of Švarc and Milnor).
* `isHyperbolicGroup_of_finite`, `isHyperbolicGroup_int`, `isHyperbolicGroup_freeGroup`: finite
  groups, the group `ℤ` and the free groups of finite rank. The word metric of a basis is
  `0`-hyperbolic (`isGromovHyperbolicWith_zero_freeGroup`), also for infinite rank.
* `isHyperbolicGroup_int_pi_iff`: `ℤ ^ ι` is hyperbolic if and only if `ι` has at most one element.
* `isGromovHyperbolicWith_zero_withGraphDist`: the vertices of a tree, with the path distance, are a
  `0`-hyperbolic space.
* `oneRelatorEquiv`: the group with generators `a₀, …, aₙ` and the relation `a₀ ⋯ aₙ = 1` is free of
  rank `n`; so it is hyperbolic (`isHyperbolicGroup_presentedGroup_prod`).

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Section 8.4.3
-/

@[expose] public section

open Set Metric Group
open scoped Pointwise
open TopComb.QuasiIsometries

namespace TopComb.GromovHyperbolic

variable {G H : Type*} [Group G] [Group H]

/-- A group is **hyperbolic** if it is a Gromov hyperbolic metric space for the word metric of some
finite generating set. -/
def IsHyperbolicGroup (G : Type*) [Group G] : Prop :=
  ∃ (S : Set G) (_ : Fact (Subgroup.closure S = ⊤)), S.Finite ∧ IsGromovHyperbolic (WithWordDist S)

theorem IsHyperbolicGroup.fg (h : IsHyperbolicGroup G) : Group.FG G :=
  let ⟨S, hS, hfin, _⟩ := h
  Group.fg_iff.2 ⟨S, hS.out, hfin⟩

/-- **Hyperbolicity does not depend on the finite generating set.** -/
theorem isHyperbolicGroup_iff_isGromovHyperbolic {S : Set G} (hS : S.Finite)
    [Fact (Subgroup.closure S = ⊤)] : IsHyperbolicGroup G ↔ IsGromovHyperbolic (WithWordDist S) :=
  ⟨fun ⟨_, _, hT, h⟩ ↦ (isQuasiIsometric_withWordDist hS hT).isGromovHyperbolic_iff.2 h,
    fun h ↦ ⟨S, ‹_›, hS, h⟩⟩

/-- A group is hyperbolic if and only if it is finitely generated and a hyperbolic space for the
word metric of **every** finite generating set. -/
theorem isHyperbolicGroup_iff_forall : IsHyperbolicGroup G ↔ Group.FG G ∧
    ∀ (S : Set G) [Fact (Subgroup.closure S = ⊤)], S.Finite →
      IsGromovHyperbolic (WithWordDist S) := by
  refine ⟨fun h ↦ ⟨h.fg, fun S _ hS ↦ (isHyperbolicGroup_iff_isGromovHyperbolic hS).1 h⟩, ?_⟩
  rintro ⟨hG, h⟩
  obtain ⟨S, hS, hfin⟩ := Group.fg_iff.1 hG
  have := Fact.mk hS
  exact ⟨S, this, hfin, h S hfin⟩

/-- **Hyperbolicity of groups is invariant under quasi-isometries.** -/
theorem isHyperbolicGroup_iff_of_isQuasiIsometric {S : Set G} {T : Set H} (hS : S.Finite)
    (hT : T.Finite) [Fact (Subgroup.closure S = ⊤)] [Fact (Subgroup.closure T = ⊤)]
    (h : IsQuasiIsometric (WithWordDist S) (WithWordDist T)) :
    IsHyperbolicGroup G ↔ IsHyperbolicGroup H := by
  rw [isHyperbolicGroup_iff_isGromovHyperbolic hS, isHyperbolicGroup_iff_isGromovHyperbolic hT]
  exact h.isGromovHyperbolic_iff

/-- A group is hyperbolic if and only if it is finitely generated and quasi-isometric to a
hyperbolic space that is roughly geodesic, for instance to a hyperbolic length space. -/
theorem isHyperbolicGroup_iff_of_isQuasiIsometric_space {S : Set G} (hS : S.Finite)
    [Fact (Subgroup.closure S = ⊤)] {X : Type*} [PseudoMetricSpace X] [IsRoughlyGeodesic X]
    (h : IsQuasiIsometric (WithWordDist S) X) : IsHyperbolicGroup G ↔ IsGromovHyperbolic X :=
  (isHyperbolicGroup_iff_isGromovHyperbolic hS).trans h.isGromovHyperbolic_iff

/-- **Groups acting on hyperbolic spaces**: let `G` act by isometries on a hyperbolic roughly
geodesic space `X`, for instance a hyperbolic length space, such that the orbit of `x` is a net and
only finitely many elements move `x` by at most `r`, for every `r`. Then `G` is hyperbolic. -/
theorem isHyperbolicGroup_of_orbit {X : Type*} [PseudoMetricSpace X] [IsRoughlyGeodesic X]
    [IsGromovHyperbolic X] [MulAction G X] [IsIsometricSMul G X] {x : X}
    (hD : ∃ D : ℝ, ∀ y : X, ∃ g : G, dist (g • x) y ≤ D)
    (hfin : ∀ r : ℝ, (displacementSet G x r).Finite) : IsHyperbolicGroup G := by
  obtain ⟨S, hS, hSfin⟩ := Group.fg_iff.1 (group_fg_of_finite_displacementSet hD hfin)
  have := Fact.mk hS
  exact (isHyperbolicGroup_iff_of_isQuasiIsometric_space hSfin
    (isQuasiIsometric_withWordDist_of_orbit hD hfin hSfin)).2 ‹_›

/-! ### Finite kernels, finite index -/

/-- **A homomorphism `G → H` with finite kernel and image of finite index**: `G` is hyperbolic if
and only if `H` is hyperbolic, provided that `H` is finitely generated. -/
theorem isHyperbolicGroup_iff_of_monoidHom [Group.FG H] (φ : G →* H) [Finite φ.ker]
    [φ.range.FiniteIndex] : IsHyperbolicGroup G ↔ IsHyperbolicGroup H := by
  obtain ⟨S, hS, hSfin⟩ := Group.fg_iff.1 (group_fg_of_finite_ker_of_finiteIndex_range φ)
  obtain ⟨T, hT, hTfin⟩ := Group.fg_iff.1 ‹Group.FG H›
  have := Fact.mk hS
  have := Fact.mk hT
  obtain ⟨_, _, h⟩ := exists_isQuasiIsometry_monoidHom φ hSfin hTfin
  exact isHyperbolicGroup_iff_of_isQuasiIsometric hSfin hTfin h.isQuasiIsometric

theorem IsHyperbolicGroup.of_mulEquiv (h : IsHyperbolicGroup H) (e : G ≃* H) :
    IsHyperbolicGroup G := by
  have := h.fg
  have : (e : G →* H).range.FiniteIndex := by
    rw [MonoidHom.range_eq_top.2 e.surjective]; infer_instance
  have : Finite (e : G →* H).ker := by
    rw [(MonoidHom.ker_eq_bot_iff _).2 e.injective]; infer_instance
  exact (isHyperbolicGroup_iff_of_monoidHom (e : G →* H)).2 h

/-- Hyperbolicity is invariant under isomorphisms. -/
theorem isHyperbolicGroup_congr (e : G ≃* H) : IsHyperbolicGroup G ↔ IsHyperbolicGroup H :=
  ⟨fun h ↦ h.of_mulEquiv e.symm, fun h ↦ h.of_mulEquiv e⟩

/-- A subgroup of finite index of a finitely generated group. -/
theorem isHyperbolicGroup_subgroup_iff [Group.FG G] (K : Subgroup G) [K.FiniteIndex] :
    IsHyperbolicGroup K ↔ IsHyperbolicGroup G := by
  have : K.subtype.range.FiniteIndex := by rwa [K.range_subtype]
  have : Finite K.subtype.ker := by rw [K.ker_subtype]; infer_instance
  exact isHyperbolicGroup_iff_of_monoidHom K.subtype

/-- **The product with a finite group**: `G × F` is hyperbolic if and only if `G` is hyperbolic. -/
theorem isHyperbolicGroup_prod_iff [Finite H] :
    IsHyperbolicGroup (G × H) ↔ IsHyperbolicGroup G := by
  have h1 : (MonoidHom.fst G H).range = ⊤ :=
    MonoidHom.range_eq_top.2 (fun g ↦ ⟨(g, 1), rfl⟩)
  have : (MonoidHom.fst G H).range.FiniteIndex := by rw [h1]; infer_instance
  have : Finite (MonoidHom.fst G H).ker := by
    refine Finite.of_injective (fun x : (MonoidHom.fst G H).ker ↦ (x : G × H).2) ?_
    rintro ⟨⟨a, b⟩, ha⟩ ⟨⟨a', b'⟩, ha'⟩ h
    have ha : a = 1 := ha
    have ha' : a' = 1 := ha'
    have h : b = b' := h
    subst ha ha' h
    rfl
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := h.fg
    have : Group.FG G := Group.fg_of_surjective (f := MonoidHom.fst G H) fun g ↦ ⟨(g, 1), rfl⟩
    exact (isHyperbolicGroup_iff_of_monoidHom (MonoidHom.fst G H)).1 h
  · have := h.fg
    exact (isHyperbolicGroup_iff_of_monoidHom (MonoidHom.fst G H)).2 h

/-! ### Trees and free groups -/

/-- **The vertices of a tree, with the path distance, are a `0`-hyperbolic space.** -/
theorem isGromovHyperbolicWith_zero_withGraphDist {V : Type*} {Γ : SimpleGraph V}
    [Fact Γ.Connected] (hΓ : Γ.IsTree) : IsGromovHyperbolicWith 0 Γ.WithGraphDist := by
  have h : IsTreeDist Γ (fun _ ↦ 1) fun u v ↦ (Γ.dist u v : ℝ) := by
    refine .of_exists hΓ (fun _ ↦ zero_le_one) fun u v ↦ ?_
    obtain ⟨p, hp, hlen⟩ := (hΓ.connected.preconnected u v).exists_path_of_dist
    exact ⟨p, hp, by simp [hlen]⟩
  exact h.isGromovHyperbolicWith_zero (f := fun x ↦ x.toVert) fun x y ↦ rfl

section FreeGroup

variable {α : Type*}

/-- The word length of a basis of a free group is the length of the reduced word. -/
theorem wordLength_range_of [DecidableEq α] (g : FreeGroup α) :
    wordLength (range (FreeGroup.of : α → FreeGroup α)) g = g.norm := by
  apply le_antisymm
  · refine wordLength_le_of_mem_symmUnit_pow ?_
    have key (l : List (α × Bool)) :
        FreeGroup.mk l ∈ symmUnit (range (FreeGroup.of : α → FreeGroup α)) ^ l.length := by
      induction l with
      | nil => simp [← FreeGroup.one_eq_mk]
      | cons a l ih =>
        rw [← List.singleton_append, ← FreeGroup.mul_mk, List.length_append, List.length_singleton,
          pow_add, pow_one]
        refine mul_mem_mul ?_ ih
        obtain ⟨a, _ | _⟩ := a
        · refine Or.inl (Or.inr ⟨a, ?_⟩)
          rfl
        · exact Or.inl (Or.inl ⟨a, rfl⟩)
    have h := key g.toWord
    rwa [FreeGroup.mk_toWord] at h
  · have key (n : ℕ) : ∀ g ∈ symmUnit (range (FreeGroup.of : α → FreeGroup α)) ^ n, g.norm ≤ n := by
      induction n with
      | zero => intro g hg; simp_all
      | succ n ih =>
        intro g hg
        rw [pow_succ] at hg
        obtain ⟨a, ha, b, hb, rfl⟩ := hg
        refine (FreeGroup.norm_mul_le a b).trans (add_le_add (ih a ha) ?_)
        rcases hb with (⟨c, rfl⟩ | ⟨c, hc⟩) | rfl
        · simp
        · rw [← FreeGroup.norm_inv_eq, ← hc]
          simp
        · simp
    exact key _ g (mem_symmUnit_pow_wordLength (FreeGroup.closure_range_of α) g)

/-- **Free groups are `0`-hyperbolic for the word metric of a basis**, for any rank. -/
theorem isGromovHyperbolicWith_zero_freeGroup
    [Fact (Subgroup.closure (range (FreeGroup.of : α → FreeGroup α)) = ⊤)] :
    IsGromovHyperbolicWith 0 (WithWordDist (range (FreeGroup.of : α → FreeGroup α))) := by
  classical
  -- The Gromov product is the length of the common prefix of the reduced words.
  have hd (x y : WithWordDist (range (FreeGroup.of : α → FreeGroup α))) :
      dist x y = (x.toGroup⁻¹ * y.toGroup).norm := by
    rw [dist_withWordDist, wordDist_def, wordLength_range_of]
  refine ⟨le_rfl, fun w x y z ↦ ?_⟩
  have key (x y : WithWordDist (range (FreeGroup.of : α → FreeGroup α))) :
      gromovProduct w x y = (List.commonPrefixLength (w.toGroup⁻¹ * x.toGroup).toWord
        (w.toGroup⁻¹ * y.toGroup).toWord : ℝ) := by
    have h := FreeGroup.norm_inv_mul_add_two_mul_commonPrefixLength
      (w.toGroup⁻¹ * x.toGroup) (w.toGroup⁻¹ * y.toGroup)
    rw [show (w.toGroup⁻¹ * x.toGroup)⁻¹ * (w.toGroup⁻¹ * y.toGroup) = x.toGroup⁻¹ * y.toGroup by
      group] at h
    have h' := congrArg (Nat.cast (R := ℝ)) h
    push_cast at h'
    rw [gromovProduct_eq, hd, hd, hd]
    linarith
  rw [key, key, key, sub_zero, ← Nat.cast_min]
  exact_mod_cast List.min_commonPrefixLength_le _ _ _

variable (α) in
/-- **Free groups of finite rank are hyperbolic.** -/
theorem isHyperbolicGroup_freeGroup [Finite α] : IsHyperbolicGroup (FreeGroup α) :=
  have : Fact (Subgroup.closure (range (FreeGroup.of : α → FreeGroup α)) = ⊤) :=
    ⟨FreeGroup.closure_range_of α⟩
  ⟨_, this, finite_range _, isGromovHyperbolicWith_zero_freeGroup.isGromovHyperbolic⟩

end FreeGroup

/-- The group `ℤ` is hyperbolic. -/
theorem isHyperbolicGroup_int : IsHyperbolicGroup (Multiplicative ℤ) :=
  (isHyperbolicGroup_congr FreeGroup.mulEquivIntOfUnique).1 (isHyperbolicGroup_freeGroup Unit)

/-- Finite groups are hyperbolic. -/
theorem isHyperbolicGroup_of_finite [Finite G] : IsHyperbolicGroup G := by
  have h1 : IsHyperbolicGroup (FreeGroup Empty) := isHyperbolicGroup_freeGroup Empty
  exact (isHyperbolicGroup_congr (MulEquiv.uniqueProd (M := G) (N := FreeGroup Empty))).1
    (isHyperbolicGroup_prod_iff.2 h1)

/-- **The group `ℤ ^ ι` is hyperbolic if and only if `ι` has at most one element.** -/
theorem isHyperbolicGroup_int_pi_iff (ι : Type*) [Finite ι] :
    IsHyperbolicGroup (Multiplicative (ι → ℤ)) ↔ Subsingleton ι := by
  have := Fintype.ofFinite ι
  obtain ⟨S, hS, hSfin⟩ := Group.fg_iff.1 (inferInstance : Group.FG (Multiplicative (ι → ℤ)))
  have := Fact.mk hS
  rw [isHyperbolicGroup_iff_isGromovHyperbolic hSfin,
    (isQuasiIsometric_int_pi ι hSfin).isGromovHyperbolic_iff, isGromovHyperbolic_normedSpace_iff,
    rank_fun', ← Fintype.card_le_one_iff_subsingleton]
  exact_mod_cast Iff.rfl

/-! ### One relation `a₀ a₁ ⋯ aₙ = 1` -/

section OneRelator

/-- The word `a₀ a₁ ⋯ aₙ` in the free group with the basis `a₀, …, aₙ`. -/
def prodOfGenerators (n : ℕ) : FreeGroup (Fin n) := (List.ofFn FreeGroup.of).prod

theorem lift_prodOfGenerators {n : ℕ} (f : Fin n → G) :
    FreeGroup.lift f (prodOfGenerators n) = (List.ofFn f).prod := by
  rw [prodOfGenerators, map_list_prod, List.map_ofFn]
  congr 2
  ext i
  simp

/-- **The group with generators `a₀, …, aₙ` and the relation `a₀ a₁ ⋯ aₙ = 1` is free of rank `n`**:
the last generator is the inverse of the product of the others. -/
noncomputable def oneRelatorEquiv (n : ℕ) :
    PresentedGroup {prodOfGenerators (n + 1)} ≃* FreeGroup (Fin n) :=
  MonoidHom.toMulEquiv
    (PresentedGroup.toGroup
      (f := Fin.snoc (α := fun _ ↦ FreeGroup (Fin n)) FreeGroup.of (prodOfGenerators n)⁻¹) (by
        rintro r rfl
        rw [lift_prodOfGenerators, List.ofFn_succ', List.concat_eq_append, List.prod_append]
        simp [prodOfGenerators]))
    (FreeGroup.lift fun i ↦ PresentedGroup.of i.castSucc)
    (by
      refine PresentedGroup.ext fun i ↦ ?_
      have h : ((List.ofFn fun i : Fin (n + 1) ↦
          (PresentedGroup.of i : PresentedGroup {prodOfGenerators (n + 1)}))).prod = 1 := by
        have h1 := PresentedGroup.one_of_mem (rels := {prodOfGenerators (n + 1)}) (mem_singleton _)
        rwa [prodOfGenerators, map_list_prod, List.map_ofFn] at h1
      rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton] at h
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [MonoidHom.comp_apply, PresentedGroup.toGroup.of, Fin.snoc_last, map_inv,
          lift_prodOfGenerators, MonoidHom.id_apply]
        exact inv_eq_of_mul_eq_one_right h
      · simp)
    (by
      refine FreeGroup.ext_hom _ _ fun i ↦ ?_
      simp)

/-- **The group with generators `a₀, …, aₙ` and the relation `a₀ a₁ ⋯ aₙ = 1` is hyperbolic.** -/
theorem isHyperbolicGroup_presentedGroup_prod (n : ℕ) :
    IsHyperbolicGroup (PresentedGroup {prodOfGenerators (n + 1)}) :=
  (isHyperbolicGroup_congr (oneRelatorEquiv n)).2 (isHyperbolicGroup_freeGroup (Fin n))

end OneRelator

end TopComb.GromovHyperbolic
