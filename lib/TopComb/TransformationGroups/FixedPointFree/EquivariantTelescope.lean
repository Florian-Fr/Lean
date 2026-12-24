module

public import TopComb.EuclideanTelescopes.Shear
public import TopComb.TransformationGroups.FixedPointFree.JoinMaps
public import TauCeti.Topology.Homotopy.HomotopyEquiv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Actions on euclidean spaces with prescribed fixed point set

Let `G` be a topological group, `ρ` an orthogonal representation of `G` on a finite-dimensional
normed space `V` with `V^G = 0`, and `h : S(V) → S(V)` an equivariant map which is homotopic to a
constant (without regard to the action). Let `O` be an open subset of a finite-dimensional normed
space `F` on which `G` acts trivially.

The set `W = {(v, z) ∈ V × F | v ≠ 0 or z ∈ O}` is open in `E = V × F`, and the telescope of the
equivariant open embedding

`e(x, y) = (h'(x) + δ(h'(x)) y / √(1 + ‖y‖²), x)`, `h'(v, z) = (‖v‖ h(v/‖v‖), z)`,

of `W × E` in itself is homeomorphic to `E × E`. Its fixed point set is the telescope of the
restriction of `e` to `O × F`, which is homeomorphic to `O × F`.

* `TopComb.exists_mulAction_of_nullhomotopic`: there is an action of `G` on `E × E` whose fixed
  point set is homeomorphic to `O × F`.
* `TopComb.exists_mulAction_euclideanSpace`: for every `n ≥ 2 (dim V + dim F)` there is an action of
  `G` on `ℝⁿ` whose fixed point set is homotopy equivalent to `O`.

These actions are used for Theorems I.8.3 and I.8.4 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972), pp. 61–62.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module
open scoped ContinuousMap

namespace TopComb

variable {G : Type*} [Group G] [TopologicalSpace G]

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem ballSquash_isometry (g : E ≃ₗᵢ[ℝ] E) (y : E) : ballSquash (g y) = g (ballSquash y) := by
  rw [ballSquash, ballSquash, g.norm_map, map_smul]

/-- **The telescope of an equivariant null-homotopic map.** Let `G` act linearly and isometrically
on `E`, let `U ⊆ E` be open and invariant, and let `h : U → U` be an equivariant map which is
homotopic to a constant. Let `δ : U → (0, ∞)` be a continuous invariant function such that the ball
of radius `δ(w)` about `w` lies in `U`. Then there are an action of `G` on `E × E` and equivariant
open embeddings `jₙ` of `U × E` in `E × E` with `jₙ₊₁ ∘ e = jₙ` for the open embedding `e` defined
by `h` and `δ`, such that every compact set lies in the image of some `jₙ`. -/
theorem exists_mulAction_telescope {ρ : G →* (E ≃ₗᵢ[ℝ] E)}
    (hρ : Continuous fun p : G × E => ρ p.1 p.2) {U : Set E} (hU : IsOpen U)
    (hUρ : ∀ g x, x ∈ U → ρ g x ∈ U) {δ : U → ℝ} (hδ : ∀ w, 0 < δ w)
    (hball : ∀ w : U, ball (w : E) (δ w) ⊆ U) (hδc : Continuous δ)
    (hδρ : ∀ g (w w' : U), (w' : E) = ρ g w → δ w' = δ w) {h : C(U, U)}
    (heq : ∀ g (w w' : U), (w' : E) = ρ g w → (h w' : E) = ρ g (h w)) (hh : h.Nullhomotopic) :
    ∃ (_ : MulAction G (E × E)) (j : ℕ → U × E → E × E), ContinuousSMul G (E × E) ∧
      (∀ n, IsOpenEmbedding (j n)) ∧
      (∀ n p, j (n + 1) (graphTube hδ hball Subtype.val h p) = j n p) ∧
      (∀ C : Set (E × E), IsCompact C → ∃ n, C ⊆ range (j n)) ∧
      ∀ g n (x x' : U) (y : E), (x' : E) = ρ g x → g • j n (x, y) = j n (x', ρ g y) := by
  let _ : MulAction G (U × E) :=
    { smul := fun g p => (⟨ρ g p.1, hUρ g _ p.1.2⟩, ρ g p.2)
      one_smul := fun p => Prod.ext (Subtype.ext (congrArg (· (p.1 : E)) (map_one ρ)))
        (congrArg (· p.2) (map_one ρ))
      mul_smul := fun g g' p => Prod.ext (Subtype.ext (congrArg (· (p.1 : E)) (map_mul ρ g g')))
        (congrArg (· p.2) (map_mul ρ g g')) }
  have hsmul (g : G) (p : U × E) : g • p = (⟨ρ g p.1, hUρ g _ p.1.2⟩, ρ g p.2) := rfl
  have hcs : ContinuousSMul G (U × E) := ⟨by
    simp only [hsmul]
    refine .prodMk (.subtype_mk ?_ _) ?_
    · exact hρ.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))
    · exact hρ.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))⟩
  have he : IsOpenEmbedding (graphTube hδ hball Subtype.val h) :=
    isOpenEmbedding_graphTube hU hδ hball hδc hU.isOpenEmbedding_subtypeVal h.continuous
  have hcomm (g : G) (p : U × E) : graphTube hδ hball Subtype.val h (g • p) =
      g • graphTube hδ hball Subtype.val h p := by
    refine Prod.ext (Subtype.ext ?_) rfl
    have h1 := heq g p.1 ⟨ρ g p.1, hUρ g _ p.1.2⟩ rfl
    have h2 := hδρ g (h p.1) (h ⟨ρ g p.1, hUρ g _ p.1.2⟩) h1
    change (h ⟨ρ g p.1, hUρ g _ p.1.2⟩ : E) + δ (h ⟨ρ g p.1, hUρ g _ p.1.2⟩) •
      ballSquash (ρ g p.2) = ρ g ((h p.1 : E) + δ (h p.1) • ballSquash p.2)
    rw [h1, h2, ballSquash_isometry, map_add, map_smul]
  let _ := Telescope.mulAction (he := he) hcomm
  have hcs' := Telescope.continuousSMul (he := he) hcomm
  obtain ⟨φ⟩ := nonempty_homeomorph_telescope_graphTube hU hδ hball hδc hh
  let _ : MulAction G (E × E) := φ.toEquiv.mulAction G
  have hφ (g : G) (y : Telescope he) : g • φ.symm y = φ.symm (g • y) :=
    congrArg (fun y => φ.symm (g • y)) (φ.apply_symm_apply y)
  refine ⟨inferInstance, fun n => φ.symm ∘ Telescope.stage he n, ⟨?_⟩,
    fun n => φ.symm.isOpenEmbedding.comp (Telescope.isOpenEmbedding_stage n), fun n p =>
      congrArg φ.symm (Telescope.stage_succ n p), fun C hC => ?_, fun g n x x' y hx => ?_⟩
  · exact φ.symm.continuous.comp (continuous_smul.comp
      (continuous_fst.prodMk (φ.continuous.comp continuous_snd)))
  · obtain ⟨n, hn⟩ := Telescope.exists_subset_range_stage (hC.image φ.continuous)
    refine ⟨n, fun x hx => ?_⟩
    obtain ⟨p, hp⟩ := hn (mem_image_of_mem _ hx)
    exact ⟨p, (congrArg φ.symm hp).trans (φ.symm_apply_apply x)⟩
  · obtain rfl : x' = ⟨ρ g x, hUρ g _ x.2⟩ := Subtype.ext hx
    exact hφ g _

end General

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (F) in
/-- The representation of `G` on `V × F` which is `ρ` on `V` and trivial on `F`. -/
def prodTrivial (ρ : G →* (V ≃ₗᵢ[ℝ] V)) : G →* ((V × F) ≃ₗᵢ[ℝ] (V × F)) where
  toFun g := ⟨(ρ g).toLinearEquiv.prodCongr (.refl ℝ F), fun p => by
    change ‖(ρ g p.1, p.2)‖ = ‖p‖
    rw [Prod.norm_def, Prod.norm_def, (ρ g).norm_map]⟩
  map_one' := LinearIsometryEquiv.ext fun p => by
    change (ρ 1 p.1, p.2) = p
    rw [map_one]
    rfl
  map_mul' g g' := LinearIsometryEquiv.ext fun p => by
    change (ρ (g * g') p.1, p.2) = (ρ g (ρ g' p.1), p.2)
    rw [map_mul]
    rfl

omit [TopologicalSpace G] in
theorem prodTrivial_apply (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (g : G) (p : V × F) :
    prodTrivial F ρ g p = (ρ g p.1, p.2) := rfl

theorem ballSquash_zero_prod (y : F) : ballSquash ((0 : V), y) = (0, ballSquash y) := by
  rw [ballSquash, ballSquash, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg y), Prod.smul_mk,
    smul_zero]

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ F]

/-- **Actions on euclidean spaces from equivariant maps of degree zero.** Let `ρ` be an orthogonal
representation of `G` on `V` with `V^G = 0` and let `h : S(V) → S(V)` be an equivariant map which is
homotopic to a constant. For every open subset `O` of a finite-dimensional normed space `F` there is
an action of `G` on `(V × F) × (V × F)` whose fixed point set is homeomorphic to `O × F`. An
element of `G` acts trivially on this space if and only if it acts trivially on `V`. -/
theorem exists_mulAction_of_nullhomotopic {ρ : G →* (V ≃ₗᵢ[ℝ] V)}
    (hρ : Continuous fun p : G × V => ρ p.1 p.2) (hfix : ∀ v, (∀ g, ρ g v = v) → v = 0)
    {h : C(sphere (0 : V) 1, sphere (0 : V) 1)} (hh : h.Nullhomotopic)
    (heq : ∀ g (x y : sphere (0 : V) 1), (y : V) = ρ g x → (h y : V) = ρ g (h x)) {O : Set F}
    (hO : IsOpen O) :
    ∃ _ : MulAction G ((V × F) × (V × F)), ContinuousSMul G ((V × F) × (V × F)) ∧
      Nonempty (O × F ≃ₜ MulAction.fixedPoints G ((V × F) × (V × F))) ∧
      ∀ g : G, (∀ x : (V × F) × (V × F), g • x = x) ↔ ρ g = 1 := by
  have hW := isOpen_joinOpen (V := V) hO
  obtain ⟨δ, hδc, hδ, hball, hδi⟩ := exists_continuous_radius hW
  have hmem (g : G) (p : V × F) : prodTrivial F ρ g p ∈ joinOpen V O ↔ p ∈ joinOpen V O := by
    rw [prodTrivial_apply]
    exact or_congr_left (not_congr (map_eq_zero_iff (ρ g) (ρ g).injective))
  obtain ⟨_, j, hcs, hj, hje, hcpt, hjg⟩ := exists_mulAction_telescope (ρ := prodTrivial F ρ)
    (h := joinOpenMap h O) ((hρ.comp (continuous_fst.prodMk (continuous_fst.comp
      continuous_snd))).prodMk (continuous_snd.comp continuous_snd)) hW
    (fun g p hp => (hmem g p).2 hp) hδ hball hδc
    (fun g w w' hw => by
      rw [← hδi (prodTrivial F ρ g).toIsometryEquiv (hmem g) w]
      exact congrArg δ (Subtype.ext hw))
    (fun g w w' hw => by
      have h1 : w'.1.1 = ρ g w.1.1 := congrArg Prod.fst hw
      have h2 : w'.1.2 = (prodTrivial F ρ g w.1).2 := congrArg Prod.snd hw
      refine Prod.ext ?_ h2
      change sphereCone h w'.1.1 = ρ g (sphereCone h w.1.1)
      rw [h1, sphereCone_equivariant (heq g)])
    (nullhomotopic_joinOpenMap hh O)
  refine ⟨inferInstance, hcs, ?_, fun g => ⟨fun hg => LinearIsometryEquiv.ext fun v => ?_,
    fun hg x => ?_⟩⟩
  · -- the fixed points of the stages
    let k : O × F → joinOpen V O × (V × F) := fun p =>
      (⟨(0, p.1), zero_mem_joinOpen.2 p.1.2⟩, (0, p.2))
    have hk : IsEmbedding k := by
      have h1 : Continuous fun p : joinOpen V O × (V × F) => (p.1.1.2, p.2.2) := by fun_prop
      exact .of_comp (by fun_prop) h1 (IsEmbedding.subtypeVal.prodMap .id)
    have hjk (n : ℕ) (x : joinOpen V O) (y : V × F) :
        j n (x, y) ∈ MulAction.fixedPoints G ((V × F) × (V × F)) ↔ (x, y) ∈ range k := by
      constructor
      · intro hx
        have h1 (g : G) : ρ g x.1.1 = x.1.1 ∧ ρ g y.1 = y.1 := by
          have h2 := hx g
          rw [hjg g n x ⟨_, (hmem g x).2 x.2⟩ y rfl] at h2
          have h3 := (hj n).injective h2
          exact ⟨congrArg (fun p : joinOpen V O × (V × F) => p.1.1.1) h3,
            congrArg (fun p : joinOpen V O × (V × F) => p.2.1) h3⟩
        have h2 := hfix _ fun g => (h1 g).1
        have h3 := hfix _ fun g => (h1 g).2
        refine ⟨(⟨x.1.2, x.2.resolve_left fun h => h h2⟩, y.2), ?_⟩
        exact Prod.ext (Subtype.ext (Prod.ext h2.symm rfl)) (Prod.ext h3.symm rfl)
      · rintro ⟨p, hp⟩ g
        rw [← hp, hjg g n (k p).1 (k p).1 _ (Prod.ext (map_zero (ρ g)).symm rfl)]
        exact congrArg (j n) (Prod.ext rfl (Prod.ext (map_zero (ρ g)) rfl))
    let δ₀ : O → ℝ := fun z => δ ⟨(0, z), zero_mem_joinOpen.2 z.2⟩
    have hδ₀ (z : O) : ball (z : F) (δ₀ z) ⊆ O := fun x hx => by
      refine (zero_mem_joinOpen (V := V)).1 (hball ⟨(0, z), zero_mem_joinOpen.2 z.2⟩ ?_)
      rw [mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact hx
    refine nonempty_homeomorph_of_stages hO (δ := δ₀) (fun z => hδ _) hδ₀ (by fun_prop)
      (j := fun n p => ⟨j n (k p), (hjk n _ _).2 ⟨p, rfl⟩⟩) (fun n => ⟨?_, ?_⟩) (fun n p => ?_)
      fun C hC => ?_
    · exact .of_comp (((hj n).continuous.comp hk.continuous).subtype_mk _) continuous_subtype_val
        ((hj n).isEmbedding.comp hk)
    · have h1 : range (fun p => (⟨j n (k p), (hjk n _ _).2 ⟨p, rfl⟩⟩ :
          MulAction.fixedPoints G ((V × F) × (V × F)))) = Subtype.val ⁻¹' range (j n) := by
        ext y
        constructor
        · rintro ⟨p, rfl⟩
          exact ⟨k p, rfl⟩
        · rintro ⟨x, hx⟩
          obtain ⟨p, hp⟩ := (hjk n x.1 x.2).1 (hx ▸ y.2)
          exact ⟨p, Subtype.ext ((congrArg (j n) hp).trans hx)⟩
      rw [h1]
      exact (hj n).isOpen_range.preimage continuous_subtype_val
    · refine Subtype.ext ((congrArg (j (n + 1)) ?_).trans (hje n (k p)))
      refine Prod.ext (Subtype.ext ?_) rfl
      have h1 : joinOpenMap h O (k p).1 = (k p).1 :=
        Subtype.ext (Prod.ext (sphereCone_zero h) rfl)
      change ((0 : V), (p.1 : F) + δ₀ p.1 • ballSquash p.2) =
        ((joinOpenMap h O (k p).1 : joinOpen V O) : V × F) + δ (joinOpenMap h O (k p).1) •
          ballSquash ((0 : V), p.2)
      rw [h1, ballSquash_zero_prod, Prod.smul_mk, smul_zero]
      exact Prod.ext (add_zero 0).symm rfl
    · obtain ⟨n, hn⟩ := hcpt _ (hC.image continuous_subtype_val)
      refine ⟨n, fun y hy => ?_⟩
      obtain ⟨x, hx⟩ := hn (mem_image_of_mem _ hy)
      obtain ⟨p, hp⟩ := (hjk n x.1 x.2).1 (hx ▸ y.2)
      exact ⟨p, Subtype.ext ((congrArg (j n) hp).trans hx)⟩
  · by_cases hv : v = 0
    · rw [hv, map_zero, map_zero]
    · have h1 := hg (j 0 (⟨(v, 0), .inl hv⟩, 0))
      rw [hjg g 0 _ ⟨_, (hmem g (v, 0)).2 (.inl hv)⟩ _ rfl] at h1
      exact congrArg (fun p : joinOpen V O × (V × F) => p.1.1.1) ((hj 0).injective h1)
  · obtain ⟨n, hn⟩ := hcpt {x} isCompact_singleton
    obtain ⟨⟨w, y⟩, hx⟩ := hn rfl
    have h1 (p : V × F) : prodTrivial F ρ g p = p := by
      rw [prodTrivial_apply, hg]
      rfl
    rw [← hx, hjg g n w w y (h1 w).symm, h1]

/-- **Actions on `ℝⁿ` from equivariant maps of degree zero.** Let `ρ` be an orthogonal
representation of `G` on `V` with `V^G = 0` and let `h : S(V) → S(V)` be an equivariant map which is
homotopic to a constant. Let `O` be an open subset of a finite-dimensional normed space `F`. For
every `n ≥ 2 (dim V + dim F)` there is an action of `G` on `ℝⁿ` whose fixed point set is homotopy
equivalent to `O`. An element of `G` acts trivially on `ℝⁿ` if and only if it acts
trivially on `V`. -/
theorem exists_mulAction_euclideanSpace {ρ : G →* (V ≃ₗᵢ[ℝ] V)}
    (hρ : Continuous fun p : G × V => ρ p.1 p.2) (hfix : ∀ v, (∀ g, ρ g v = v) → v = 0)
    {h : C(sphere (0 : V) 1, sphere (0 : V) 1)} (hh : h.Nullhomotopic)
    (heq : ∀ g (x y : sphere (0 : V) 1), (y : V) = ρ g x → (h y : V) = ρ g (h x)) {O : Set F}
    (hO : IsOpen O) {n : ℕ} (hn : 2 * (finrank ℝ V + finrank ℝ F) ≤ n) :
    ∃ _ : MulAction G (EuclideanSpace ℝ (Fin n)), ContinuousSMul G (EuclideanSpace ℝ (Fin n)) ∧
      Nonempty (MulAction.fixedPoints G (EuclideanSpace ℝ (Fin n)) ≃ₕ O) ∧
      ∀ g : G, (∀ x : EuclideanSpace ℝ (Fin n), g • x = x) ↔ ρ g = 1 := by
  obtain ⟨_, hcs, ⟨φ⟩, hker⟩ := exists_mulAction_of_nullhomotopic (F := F) hρ hfix hh heq hO
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  let _ : MulAction G (((V × F) × (V × F)) × EuclideanSpace ℝ (Fin k)) :=
    { smul := fun g x => (g • x.1, x.2)
      one_smul := fun x => Prod.ext (one_smul G x.1) rfl
      mul_smul := fun g g' x => Prod.ext (mul_smul g g' x.1) rfl }
  have hX (g : G) (x : ((V × F) × (V × F)) × EuclideanSpace ℝ (Fin k)) :
      g • x = (g • x.1, x.2) := rfl
  let l : EuclideanSpace ℝ (Fin (2 * (finrank ℝ V + finrank ℝ F) + k)) ≃L[ℝ]
      ((V × F) × (V × F)) × EuclideanSpace ℝ (Fin k) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp; ring)
  let _ : MulAction G (EuclideanSpace ℝ (Fin (2 * (finrank ℝ V + finrank ℝ F) + k))) :=
    l.toEquiv.mulAction G
  have hl (g : G) (x) : l (g • x) = g • l x := l.apply_symm_apply _
  refine ⟨inferInstance, ⟨?_⟩, ?_, fun g => ⟨fun hg => (hker g).1 fun x => ?_,
    fun hg x => l.injective ?_⟩⟩
  · refine l.symm.continuous.comp ?_
    simp only [hX]
    exact (continuous_smul.comp (continuous_fst.prodMk (continuous_fst.comp
      (l.continuous.comp continuous_snd)))).prodMk
      (continuous_snd.comp (l.continuous.comp continuous_snd))
  · have h1 (x) : x ∈ MulAction.fixedPoints G
        (EuclideanSpace ℝ (Fin (2 * (finrank ℝ V + finrank ℝ F) + k))) ↔
        (l x).1 ∈ MulAction.fixedPoints G ((V × F) × (V × F)) := by
      refine forall_congr' fun g => ?_
      rw [← l.injective.eq_iff, hl, hX]
      exact ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h rfl⟩
    let ψ : MulAction.fixedPoints G
        (EuclideanSpace ℝ (Fin (2 * (finrank ℝ V + finrank ℝ F) + k))) ≃ₜ
        MulAction.fixedPoints G ((V × F) × (V × F)) × EuclideanSpace ℝ (Fin k) :=
      { toFun := fun x => (⟨(l x.1).1, (h1 x).1 x.2⟩, (l x.1).2)
        invFun := fun y => ⟨l.symm (y.1, y.2), (h1 _).2 (by
          rw [l.apply_symm_apply]
          exact y.1.2)⟩
        left_inv := fun x => Subtype.ext (l.symm_apply_apply _)
        right_inv := fun y => by simp
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    let e₁ : MulAction.fixedPoints G ((V × F) × (V × F)) × EuclideanSpace ℝ (Fin k) ≃ₕ
        MulAction.fixedPoints G ((V × F) × (V × F)) := .prodContractible _ _
    exact ⟨(ψ.toHomotopyEquiv.trans e₁).trans
      (φ.symm.toHomotopyEquiv.trans (.prodContractible O F))⟩
  · have h2 := congrArg l (hg (l.symm (x, 0)))
    rw [hl, l.apply_symm_apply] at h2
    exact congrArg Prod.fst h2
  · rw [hl, hX, (hker g).2 hg]

end TopComb
