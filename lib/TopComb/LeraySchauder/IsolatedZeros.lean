module

public import TopComb.LeraySchauder.FixedRows
public import Mathlib.Algebra.Group.Subgroup.Basic
import TopComb.Index.EquivHopf.ManifoldLocalDegree
import TopComb.LeraySchauder.CompactMap
import TopComb.LeraySchauder.EquivariantComparison
import TopComb.LeraySchauder.SubspaceReduction
import Mathlib.Topology.UrysohnsLemma

/-!
# Isolated zeros on the vectors fixed by an isotropy group

Let a finite group `G` act by linear isometries on two Euclidean spaces `V` and `W`, and let `K` be
a subgroup. The quotient `N(K) / K` acts on the spaces `V^K` and `W^K` of fixed vectors
(`TopComb.LeraySchauder.weylRep`), freely at the points with isotropy group `K`.

* `TopComb.LeraySchauder.exists_equivariant_of_family`: equivariant maps defined on finitely many
  closed sets, compatible with the action, have a common equivariant extension;
* `TopComb.LeraySchauder.exists_equivariant_finite_zeros_of_finrank_le`: approximation by
  equivariant maps with finitely many zeros on a compact set of free points, for a target of the
  same or a larger dimension;
* `TopComb.LeraySchauder.exists_isolated_zeros_on_fixedVec`: the change of an equivariant map on
  `V^K` to a map with finitely many zeros, relative to a closed set.
-/

@[expose] public section

noncomputable section

open Set Metric Module TopComb.OrbitDegree
open scoped Topology

namespace TopComb.LeraySchauder

section WeylRep

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (τ : G →* (V ≃ₗᵢ[ℝ] V)) (K : Subgroup G)

theorem apply_mem_fixedVec_of_mem_normalizer {g : G} (hg : g ∈ Subgroup.normalizer (K : Set G))
    {v : V} (hv : v ∈ fixedVec τ K) : τ g v ∈ fixedVec τ K :=
  apply_mem_fixedVec (fun a ha => by
    have h := (Subgroup.mem_normalizer_iff.1 (Subgroup.inv_mem _ hg) a).1 ha
    rwa [inv_inv] at h) hv

/-- The action of the normalizer of `K` on the vectors fixed by `K`. -/
def normalizerRep : Subgroup.normalizer (K : Set G) →* (fixedVec τ K ≃ₗᵢ[ℝ] fixedVec τ K) where
  toFun g :=
    { toFun := fun v => ⟨τ g v, apply_mem_fixedVec_of_mem_normalizer τ K g.2 v.2⟩
      invFun := fun v => ⟨τ (g⁻¹ : G) v, apply_mem_fixedVec_of_mem_normalizer τ K
        (Subgroup.inv_mem _ g.2) v.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
      left_inv := fun _ => Subtype.ext (rep_inv_apply_self (g : G) _)
      right_inv := fun _ => Subtype.ext (rep_apply_inv_self (g : G) _)
      norm_map' := fun v => (τ g).norm_map v }
  map_one' := LinearIsometryEquiv.ext fun v => Subtype.ext (by
    change τ 1 (v : V) = v
    rw [map_one]; rfl)
  map_mul' g h := LinearIsometryEquiv.ext fun v => Subtype.ext (by
    change τ ((g : G) * h) (v : V) = τ g (τ h v)
    exact rep_mul_apply _ _ _)

@[simp] theorem coe_normalizerRep_apply (g : Subgroup.normalizer (K : Set G)) (v : fixedVec τ K) :
    (normalizerRep τ K g v : V) = τ g v := rfl

/-- **The action of `N(K) / K` on the vectors fixed by `K`.** -/
def weylRep : (Subgroup.normalizer (K : Set G) ⧸ K.subgroupOf (Subgroup.normalizer (K : Set G))) →*
    (fixedVec τ K ≃ₗᵢ[ℝ] fixedVec τ K) :=
  QuotientGroup.lift _ (normalizerRep τ K) fun g hg => LinearIsometryEquiv.ext fun v =>
    Subtype.ext (v.2 g hg)

@[simp] theorem coe_weylRep_mk_apply (g : Subgroup.normalizer (K : Set G)) (v : fixedVec τ K) :
    (weylRep τ K (QuotientGroup.mk g) v : V) = τ g v := rfl

end WeylRep

section Extension

variable {G V W : Type*} [Group G] [Finite G] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {τ : G →* (V ≃ₗᵢ[ℝ] V)} {ρ : G →* (W ≃ₗᵢ[ℝ] W)}

/-- **Common equivariant extension.** Let `f j` be continuous maps on finitely many closed sets
`D j` with `f k (g x) = g (f j x)` for `x ∈ D j` and `g x ∈ D k`. There is an equivariant map on the
whole space that agrees with `f j` on `D j` for every `j`. -/
theorem exists_equivariant_of_family {J : Type*} [Finite J] {D : J → Set V}
    (hD : ∀ j, IsClosed (D j)) {f : J → V → W} (hf : ∀ j, ContinuousOn (f j) (D j))
    (hc : ∀ j k g, ∀ x ∈ D j, τ g x ∈ D k → f k (τ g x) = ρ g (f j x)) :
    ∃ Θ : C(V, W), (∀ g x, Θ (τ g x) = ρ g (Θ x)) ∧ ∀ j, EqOn Θ (f j) (D j) := by
  classical
  have := Fintype.ofFinite G
  have hmul (a b : G) (x : V) : τ (a * b) x = τ a (τ b x) := by rw [map_mul]; rfl
  have hmul' (a b : G) (x : W) : ρ (a * b) x = ρ a (ρ b x) := by rw [map_mul]; rfl
  have hone (x : V) : τ 1 x = x := by rw [map_one]; rfl
  have hone' (x : W) : ρ 1 x = x := by rw [map_one]; rfl
  let S (i : J × G) : Set V := τ i.2⁻¹ ⁻¹' D i.1
  let F (i : J × G) (x : V) : W := ρ i.2 (f i.1 (τ i.2⁻¹ x))
  have hF (i k : J × G) (x : V) (hi : x ∈ S i) (hk : x ∈ S k) : F i x = F k x := by
    have h1 : τ k.2⁻¹ x = τ (k.2⁻¹ * i.2) (τ i.2⁻¹ x) := by
      rw [← hmul, mul_assoc, mul_inv_cancel, mul_one]
    have h2 := hc i.1 k.1 (k.2⁻¹ * i.2) _ hi (h1 ▸ hk)
    change ρ i.2 _ = ρ k.2 (f k.1 (τ k.2⁻¹ x))
    rw [h1, h2, ← hmul', mul_inv_cancel_left]
  let e (x : V) : W := if h : ∃ i, x ∈ S i then F h.choose x else 0
  have he (i : J × G) (x : V) (hi : x ∈ S i) : e x = F i x := by
    have h : ∃ i, x ∈ S i := ⟨i, hi⟩
    simp only [e, h, dite_true]
    exact hF _ _ _ h.choose_spec hi
  have hS (i : J × G) : IsClosed (S i) := (hD i.1).preimage (τ i.2⁻¹).continuous
  have hcont : ContinuousOn e (⋃ i, S i) :=
    (locallyFinite_of_finite S).continuousOn_iUnion hS fun i =>
      ((ρ i.2).continuous.comp_continuousOn ((hf i.1).comp (τ i.2⁻¹).continuous.continuousOn
        fun _ hx => hx)).congr fun x hx => he i x hx
  let τ' : G →* Equiv.Perm V :=
    { toFun := fun g => (τ g).toEquiv
      map_one' := by rw [map_one]; rfl
      map_mul' := fun g h => by rw [map_mul]; rfl }
  have hSg (g : G) (i : J × G) (x : V) (hx : x ∈ S i) : τ g x ∈ S (i.1, g * i.2) := by
    change τ (g * i.2)⁻¹ (τ g x) ∈ D i.1
    rwa [← hmul, mul_inv_rev, inv_mul_cancel_right]
  obtain ⟨Θ, hΘ, hΘe⟩ := exists_equivariant_extension τ' (fun g => (τ g).continuous) ρ
    (isClosed_iUnion_of_finite hS) (f := e) (fun g x hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨_, hSg g i x hi⟩) hcont fun g x hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      change e (τ g x) = _
      rw [he _ _ (hSg g i x hi), he i x hi]
      change ρ (g * i.2) (f i.1 (τ (g * i.2)⁻¹ (τ g x))) = ρ g (ρ i.2 (f i.1 (τ i.2⁻¹ x)))
      rw [← hmul, mul_inv_rev, inv_mul_cancel_right, hmul']
  refine ⟨Θ, hΘ, fun j x hx => ?_⟩
  have hx' : x ∈ S (j, 1) := by
    change τ 1⁻¹ x ∈ D j
    rwa [inv_one, hone]
  rw [hΘe (mem_iUnion.2 ⟨_, hx'⟩), he _ _ hx']
  change ρ 1 (f j (τ 1⁻¹ x)) = f j x
  rw [inv_one, hone, hone']

end Extension

section FiniteZeros

private theorem exists_finite_zeros_aux {Q : Type*} [Group Q] [Finite Q] {A B : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] [FiniteDimensional ℝ B] (hd : finrank ℝ A ≤ finrank ℝ B)
    (α : Q →* (A ≃ₗᵢ[ℝ] A)) (β : Q →* (B ≃ₗᵢ[ℝ] B)) (F : C(A, B))
    (hF : ∀ g x, F (α g x) = β g (F x)) {C : Set A} (hC : IsCompact C)
    (hfree : ∀ x ∈ C, ∀ g, α g x = x → g = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : C(A, B), (∀ g x, H (α g x) = β g (H x)) ∧ (∀ x, ‖H x - F x‖ < ε) ∧
      {x ∈ C | H x = 0}.Finite ∧ (finrank ℝ A < finrank ℝ B → ∀ x ∈ C, H x ≠ 0) := by
  classical
  have := Fintype.ofFinite Q
  let T := EuclideanSpace ℝ (Fin (finrank ℝ B - finrank ℝ A))
  let α' : Q →* Equiv.Perm (A × T) :=
    { toFun := fun g => (α g).toEquiv.prodCongr (Equiv.refl T)
      map_one' := by rw [map_one]; rfl
      map_mul' := fun g h => by rw [map_mul]; rfl }
  let β' : Q →* (B ≃L[ℝ] B) :=
    { toFun := fun g => (β g).toContinuousLinearEquiv
      map_one' := by rw [map_one]; rfl
      map_mul' := fun g h => by rw [map_mul]; rfl }
  obtain ⟨H, -, hHe, hHd, hfin⟩ := TopComb.EquivHopf.exists_equivariant_finite_zeros
    (E := A × T) (X := A × T) (by rw [finrank_prod, finrank_euclideanSpace_fin]; omega) α'
    (fun g => (((α g).toContinuousLinearEquiv.prodCongr
      (ContinuousLinearEquiv.refl ℝ T)).contDiff.contMDiff)) β' (fun g v => (β g).norm_map v)
    ⟨fun p => F p.1, by fun_prop⟩ (fun g p => hF g p.1)
    (hC.prod (isCompact_closedBall (0 : T) 1))
    (fun p hp g hg => hfree p.1 hp.1 g (congrArg Prod.fst hg)) hε
  let S : Set T := Prod.snd '' {p ∈ C ×ˢ closedBall (0 : T) 1 | H p = 0}
  have hS : S.Finite := hfin.image _
  obtain ⟨t, ht, htS⟩ : ∃ t ∈ closedBall (0 : T) 1, finrank ℝ A < finrank ℝ B → t ∉ S := by
    by_cases h : finrank ℝ A < finrank ℝ B
    · have : Nontrivial T := by
        refine nontrivial_of_finrank_pos (R := ℝ) ?_
        rw [finrank_euclideanSpace_fin]; omega
      have hinf : (closedBall (0 : T) 1).Infinite := by
        refine infinite_of_mem_nhds 0 (closedBall_mem_nhds _ one_pos)
      obtain ⟨t, h1, h2⟩ := hinf.exists_notMem_finite hS
      exact ⟨t, h1, fun _ => h2⟩
    · exact ⟨0, mem_closedBall_self zero_le_one, fun h' => (h h').elim⟩
  refine ⟨⟨fun x => H (x, t), by fun_prop⟩, fun g x => hHe g (x, t), fun x => hHd (x, t), ?_,
    fun h x hx h0 => htS h ⟨(x, t), ⟨⟨hx, ht⟩, h0⟩, rfl⟩⟩
  exact (hfin.image Prod.fst).subset fun x hx => ⟨(x, t), ⟨⟨hx.1, ht⟩, hx.2⟩, rfl⟩

/-- Transport of an action by linear isometries. -/
private def conjRep {Q X Y : Type*} [Group Q] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃ₗᵢ[ℝ] Y) (σ : Q →* (X ≃ₗᵢ[ℝ] X)) :
    Q →* (Y ≃ₗᵢ[ℝ] Y) where
  toFun g := (e.symm.trans (σ g)).trans e
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp

private theorem conjRep_apply {Q X Y : Type*} [Group Q] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃ₗᵢ[ℝ] Y) (σ : Q →* (X ≃ₗᵢ[ℝ] X)) (g : Q)
    (x : X) : conjRep e σ g (e x) = e (σ g x) := by simp [conjRep]

/-- **Approximation with finitely many zeros.** Let a finite group act on two Euclidean spaces `A`
and `B` with `dim A ≤ dim B`. An equivariant map `F : A → B` has uniform approximations by
equivariant maps with finitely many zeros in a given compact set of free points, and with no zeros
there if `dim A < dim B`. -/
theorem exists_equivariant_finite_zeros_of_finrank_le {Q A B : Type*} [Group Q] [Finite Q]
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] [NormedAddCommGroup B]
    [InnerProductSpace ℝ B] [FiniteDimensional ℝ B] (hd : finrank ℝ A ≤ finrank ℝ B)
    (α : Q →* (A ≃ₗᵢ[ℝ] A)) (β : Q →* (B ≃ₗᵢ[ℝ] B)) (F : C(A, B))
    (hF : ∀ g x, F (α g x) = β g (F x)) {C : Set A} (hC : IsCompact C)
    (hfree : ∀ x ∈ C, ∀ g, α g x = x → g = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : C(A, B), (∀ g x, H (α g x) = β g (H x)) ∧ (∀ x, ‖H x - F x‖ < ε) ∧
      {x ∈ C | H x = 0}.Finite ∧ (finrank ℝ A < finrank ℝ B → ∀ x ∈ C, H x ≠ 0) := by
  let a := (stdOrthonormalBasis ℝ A).repr
  let b := (stdOrthonormalBasis ℝ B).repr

  obtain ⟨H, h1, h2, h3, h4⟩ := exists_finite_zeros_aux
    (by simpa only [finrank_euclideanSpace_fin] using hd) (conjRep a α) (conjRep b β)
    ⟨fun x => b (F (a.symm x)), by fun_prop⟩
    (fun g x => by
      obtain ⟨x, rfl⟩ := a.surjective x
      rw [conjRep_apply]
      simp only [ContinuousMap.coe_mk, LinearIsometryEquiv.symm_apply_apply]
      rw [hF, conjRep_apply]) (hC.image a.continuous)
    (by
      rintro _ ⟨x, hx, rfl⟩ g hg
      rw [conjRep_apply] at hg
      exact hfree x hx g (a.injective hg)) hε
  refine ⟨⟨fun x => b.symm (H (a x)), by fun_prop⟩, fun g x => ?_, fun x => ?_, ?_, ?_⟩
  · have h5 := h1 g (a x)
    change b.symm (H (a (α g x))) = β g (b.symm (H (a x)))
    rw [← conjRep_apply, h5, LinearIsometryEquiv.symm_apply_eq, ← conjRep_apply,
      LinearIsometryEquiv.apply_symm_apply]
  · have h5 := h2 (a x)
    rw [← b.symm.norm_map, map_sub] at h5
    simpa using h5
  · refine (h3.image a.symm).subset fun x hx => ⟨a x, ⟨mem_image_of_mem _ hx.1, ?_⟩, by simp⟩
    exact (LinearIsometryEquiv.map_eq_zero_iff b.symm).1 hx.2
  · intro h x hx h5
    exact h4 (by simpa only [finrank_euclideanSpace_fin] using h) _ (mem_image_of_mem _ hx)
      ((LinearIsometryEquiv.map_eq_zero_iff b.symm).1 h5)

end FiniteZeros

variable {G V W : Type*} [Group G] [Finite G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
  {τ : G →* (V ≃ₗᵢ[ℝ] V)} {ρ : G →* (W ≃ₗᵢ[ℝ] W)}

/-- **Isolated zeros on the vectors fixed by an isotropy group.** Let `Θ` be equivariant, let `U` be
a bounded set and let `B` be a closed invariant set such that `U \ B` is open and all points of
`V^K` in the closure of `U` outside `B` have isotropy group `K` and lie in `U`. If `Θ` has no zeros
in `V^K ∩ B ∩ closure U` and `dim V^K ≤ dim W^K`, there is a map `h` from `V^K` to `W^K` that agrees
with `Θ` on `B` and outside `U`, commutes with all elements of `G` that keep the point in `V^K`, and
has finitely many zeros in the closure of `U`. If `dim V^K < dim W^K`, it has none. -/
theorem exists_isolated_zeros_on_fixedVec (K : Subgroup G)
    (hd : finrank ℝ (fixedVec τ K) ≤ finrank ℝ (fixedVec ρ K)) (Θ : C(V, W))
    (hΘ : ∀ g x, Θ (τ g x) = ρ g (Θ x)) {U B : Set V} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (hUi : ∀ g, ∀ x ∈ U, τ g x ∈ U) (hB : IsClosed B)
    (hBi : ∀ g, ∀ x ∈ B, τ g x ∈ B)
    (hK : ∀ x ∈ closure U, x ∈ fixedVec τ K → x ∉ B → isotropyGroup τ x = K ∧ x ∈ U)
    (h0 : ∀ x ∈ closure U, x ∈ B → Θ x ≠ 0) :
    ∃ h : C(fixedVec τ K, fixedVec ρ K),
      (∀ x : fixedVec τ K, ((x : V) ∈ B ∨ (x : V) ∉ U) → (h x : W) = Θ x) ∧
      (∀ g, ∀ x y : fixedVec τ K, (y : V) = τ g x → (h y : W) = ρ g (h x)) ∧
      {x : fixedVec τ K | (x : V) ∈ closure U ∧ h x = 0}.Finite ∧
      (finrank ℝ (fixedVec τ K) < finrank ℝ (fixedVec ρ K) →
        ∀ x : fixedVec τ K, (x : V) ∈ closure U → h x ≠ 0) := by
  classical
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  let A := fixedVec τ K
  let X : Set V := {x ∈ closure U | x ∈ fixedVec τ K}
  have hUg (g : G) (x : V) : τ g x ∈ U ↔ x ∈ U := by
    refine ⟨fun h => ?_, hUi g x⟩
    have := hUi g⁻¹ _ h
    rwa [rep_inv_apply_self] at this
  have hUcg (g : G) (x : V) (hx : x ∈ closure U) : τ g x ∈ closure U :=
    map_mem_closure (τ g).continuous hx (hUi g)
  -- the zeros on the fixed vectors, and an invariant function
  let Z : Set V := {x ∈ closure U | Θ x = 0 ∧ x ∈ ⋃ g : G, τ g ⁻¹' (fixedVec τ K : Set V)}
  have hFc : IsClosed (fixedVec τ K : Set V) := Submodule.isClosed_of_finiteDimensional _
  have hZ : IsClosed Z := isClosed_closure.inter ((isClosed_eq Θ.continuous continuous_const).inter
    (isClosed_iUnion_of_finite fun g => hFc.preimage (τ g).continuous))
  have hZi (g : G) (x : V) (hx : x ∈ Z) : τ g x ∈ Z := by
    refine ⟨hUcg g x hx.1, by rw [hΘ, hx.2.1, map_zero], ?_⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx.2.2
    refine mem_iUnion.2 ⟨k * g⁻¹, ?_⟩
    change τ (k * g⁻¹) (τ g x) ∈ fixedVec τ K
    rwa [← rep_mul_apply, inv_mul_cancel_right]
  have hZd (x : V) (hx : x ∈ Z) : x ∉ B ∪ Uᶜ := by
    have h1 : x ∉ B := fun h => h0 x hx.1 h hx.2.1
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx.2.2
    have h2 := hK (τ k x) (hUcg k x hx.1) hk fun h => h1 (by
      have := hBi k⁻¹ _ h
      rwa [rep_inv_apply_self] at this)
    exact fun h => h.elim h1 fun h => h ((hUg k x).1 h2.2)
  obtain ⟨u, hui, hu⟩ := exists_equivariant_of_family (τ := τ) (ρ := (1 : G →* (ℝ ≃ₗᵢ[ℝ] ℝ)))
    (J := Bool) (D := fun j => bif j then Z else B ∪ Uᶜ)
    (Bool.forall_bool.2 ⟨hB.union hU.isClosed_compl, hZ⟩)
    (f := fun j _ => bif j then 1 else 0) (fun j => continuousOn_const) (by
      have hc (g : G) (x : V) (hx : x ∈ B ∪ Uᶜ) : τ g x ∈ B ∪ Uᶜ :=
        hx.imp (hBi g x) fun h h' => h ((hUg g x).1 h')
      rintro (_ | _) (_ | _) g x hx hx'
      · rfl
      · exact (hZd _ hx' (hc g x hx)).elim
      · exact (hZd _ (hZi g x hx) hx').elim
      · rfl)
  have hu0 (x : V) (hx : x ∈ B ∨ x ∉ U) : u x = 0 := hu false hx
  have hu1 (x : V) (hx : x ∈ Z) : u x = 1 := hu true hx
  have hui' (g : G) (x : V) : u (τ g x) = u x := hui g x
  let μ : V → ℝ := fun x => max 0 (min 1 (2 * u x))
  have hμc : Continuous μ := by fun_prop
  have hμI (x : V) : 0 ≤ μ x ∧ μ x ≤ 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hμ1 (x : V) (hx : 1 / 2 ≤ u x) : μ x = 1 := by
    simp only [μ]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hμ0 (x : V) (hx : x ∈ B ∨ x ∉ U) : μ x = 0 := by simp [μ, hu0 x hx]
  -- a lower bound where the function is small
  let R : Set A := {x | (x : V) ∈ closure U ∧ u x ≤ 1 / 2}
  let C : Set A := {x | (x : V) ∈ closure U ∧ 1 / 2 ≤ u x}
  have hUA : IsCompact {x : A | (x : V) ∈ closure U} := by
    have : ProperSpace A := FiniteDimensional.proper ℝ A
    exact isCompact_of_isClosed_isBounded (isClosed_closure.preimage continuous_subtype_val)
      (isBounded_preimage_coe hb.closure)
  have hRc : IsCompact R := hUA.inter_right
    (isClosed_le (u.continuous.comp continuous_subtype_val) continuous_const)
  have hCc : IsCompact C := hUA.inter_right
    (isClosed_le continuous_const (u.continuous.comp continuous_subtype_val))
  obtain ⟨m, hm, hle⟩ := exists_pos_forall_le_norm hRc (f := fun x : A => Θ x)
    (Θ.continuous.comp continuous_subtype_val).continuousOn fun x hx h => by
      have h1 : (x : V) ∈ Z := ⟨hx.1, h, mem_iUnion.2 ⟨1, by
        change τ 1 (x : V) ∈ fixedVec τ K
        rw [map_one]; exact x.2⟩⟩
      have := hx.2
      rw [hu1 _ h1] at this
      norm_num at this
  -- the approximation on the fixed vectors
  let F : C(A, fixedVec ρ K) :=
    ⟨fun x => ⟨Θ x, map_mem_fixedVec x.2 fun g => hΘ g x⟩, by fun_prop⟩
  have hiso (x : A) (hx : (x : V) ∈ closure U) (hu' : u x ≠ 0) : isotropyGroup τ (x : V) = K :=
    (hK x hx x.2 fun h => hu' (hu0 _ (Or.inl h))).1
  have hCC (x : A) (hx : x ∈ C) : isotropyGroup τ (x : V) = K :=
    hiso x hx.1 fun h => by
      have := hx.2
      rw [h] at this
      norm_num at this
  obtain ⟨H, hHe, hHd, hHf, hHn⟩ := exists_equivariant_finite_zeros_of_finrank_le hd
    (weylRep τ K) (weylRep ρ K) F (fun q => QuotientGroup.induction_on q fun g x =>
      Subtype.ext (hΘ g x)) hCc (fun x hx q => QuotientGroup.induction_on q fun g hg => by
        refine (QuotientGroup.eq_one_iff g).2 ?_
        have h1 : (g : G) ∈ isotropyGroup τ (x : V) := congrArg Subtype.val hg
        rw [hCC x hx] at h1
        exact h1) hm
  let h : C(A, fixedVec ρ K) := ⟨fun x => F x + μ x • (H x - F x), by fun_prop⟩
  have hhH (x : A) (hx : 1 / 2 ≤ u x) : h x = H x := by
    change F x + μ x • (H x - F x) = H x
    rw [hμ1 _ hx, one_smul, add_sub_cancel]
  have hhR (x : A) (hx : x ∈ R) : h x ≠ 0 := by
    intro h1
    have h2 : F x = -(μ x • (H x - F x)) := eq_neg_of_add_eq_zero_left h1
    have h3 : ‖F x‖ < m := by
      rw [h2, norm_neg, norm_smul, Real.norm_of_nonneg (hμI _).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hμI _).2).trans_lt (hHd x)
    exact h3.not_ge (hle x hx)
  have hhC (x : A) (hx : (x : V) ∈ closure U) (h1 : h x = 0) : x ∈ C ∧ H x = 0 := by
    have h2 : 1 / 2 ≤ u x := by
      by_contra h2
      exact hhR x ⟨hx, (not_le.1 h2).le⟩ h1
    exact ⟨⟨hx, h2⟩, (hhH x h2).symm.trans h1⟩
  refine ⟨h, fun x hx => ?_, fun g x y hy => ?_, hHf.subset fun x hx => hhC x hx.1 hx.2,
    fun hlt x hx h1 => hHn hlt x (hhC x hx h1).1 (hhC x hx h1).2⟩
  · change ((F x + μ x • (H x - F x) : fixedVec ρ K) : W) = Θ x
    rw [hμ0 _ hx, zero_smul, add_zero]
    rfl
  · have hFy : (F y : W) = ρ g (F x) := by
      change Θ (y : V) = ρ g (Θ x)
      rw [hy, hΘ]
    have hμy : μ y = μ x := by simp only [μ, hy, hui']
    by_cases h1 : u x = 0
    · have h2 : μ x = 0 := by simp [μ, h1]
      change ((F y + μ y • (H y - F y) : fixedVec ρ K) : W) =
        ρ g ((F x + μ x • (H x - F x) : fixedVec ρ K) : W)
      rw [hμy, h2, zero_smul, zero_smul, add_zero, add_zero, hFy]
    · have hxU : (x : V) ∈ closure U := by
        by_contra h2
        exact h1 (hu0 _ (Or.inr fun h3 => h2 (subset_closure h3)))
      have hyu : u y ≠ 0 := by rwa [hy, hui']
      have hxK := hiso x hxU h1
      have hyK := hiso y (hy ▸ hUcg g x hxU) hyu
      have hg : g ∈ Subgroup.normalizer (K : Set G) := by
        have h2 : K.map (MulAut.conj g).toMonoidHom = K := by
          conv_lhs => rw [← hxK]
          rw [← isotropyGroup_apply, ← hy, hyK]
        rw [Subgroup.mem_normalizer_iff]
        intro a
        constructor
        · intro ha
          rw [← h2]
          exact ⟨a, ha, rfl⟩
        · intro ha
          rw [← h2] at ha
          obtain ⟨b, hb', hab⟩ := ha
          have : b = a := by simpa using hab
          exact this ▸ hb'
      have h3 : y = weylRep τ K (QuotientGroup.mk ⟨g, hg⟩) x := Subtype.ext hy
      have hHy : (H y : W) = ρ g (H x) := by rw [h3, hHe]; rfl
      change (F y : W) + μ y • ((H y : W) - F y) = ρ g ((F x : W) + μ x • ((H x : W) - F x))
      rw [hμy, hFy, hHy, map_add, map_smul, map_sub]

end TopComb.LeraySchauder
