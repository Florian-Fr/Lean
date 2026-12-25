module

public import TopComb.ConfigurationCells.Bound
public import TopComb.ConfigurationRestriction.LineHomotopy
public import TopComb.ConfigurationRestriction.SumClasses
public import TopComb.WreathSquare.EpicycleEmbedding
public import TopComb.WreathSquare.InfiniteComparison

/-!
# The map of the iterated spaces to the unordered configurations

Let `d = k + 1`, `0 < ε < 1/3` and `Q_m = WreathTower k m`, the quotient of `Pe(ℝ^d, 2^m)` by the
Sylow subgroup `𝒮_m`. The Ptolemaic epicycles induce the map `orbitSphereEpicycles`
`ρ_m : Q_m → F(ℝ^d, 2^m)/𝔖_{2^m}`.

* `orbitSphereEpicycles_homotopic`: `ρ_{m+1}` is homotopic to the map
  `[x, y, s] ↦ {s + σ(ρ_m(x))/2} ∪ {-s + σ(ρ_m(y))/2}`, where `σ` is the homeomorphism of `ℝ^d` with
  the open unit ball. The homotopy moves the points along straight lines;
* `exists_fiberMap_orbitSphereEpicycles`: the pullback of `ξ_{ℝ^d,2^m}` along a map that is
  homotopic to `ρ_m` is `WreathTower.bundle k m`, hence `pull_orbitSphereEpicycles_sw`.

See Definition 2.1 and Section 4 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

@[expose] public section

noncomputable section

open Module Topology
open TopComb.Examples TopComb.Height TopComb.RegularMaps TopComb.ProjectionBundle
open TopComb.WreathSquare TopComb.WreathTower
open TopComb.Postnikov (pull pull_comp pull_id)
open TopComb.Geometry (Vec Conf UnorderedEuclidean)
open TopComb.Configuration

namespace TopComb.ConfigurationRestriction

/-! ### Equal numbers of points -/

section Cast

variable {d a b : ℕ}

/-- The identification of the ordered configurations for equal numbers of points. -/
def castConf (h : a = b) (p : Conf d a) : Conf d b :=
  ⟨fun i ↦ p.1 (Fin.cast h.symm i), p.2.comp (Fin.cast_injective _)⟩

/-- The identification of the unordered configurations for equal numbers of points. -/
def castMap (d : ℕ) (h : a = b) : C(UnorderedEuclidean d a, UnorderedEuclidean d b) :=
  h ▸ .id _

theorem castMap_proj (h : a = b) (p : Conf d a) :
    castMap d h (proj d a p) = proj d b (castConf h p) := by
  subst h
  rfl

theorem pull_castMap_injective (h : a = b) (i : ℕ) :
    Function.Injective (pull (castMap d h) R i) := by
  subst h
  exact Function.LeftInverse.injective (g := id) fun x ↦ pull_id x

theorem pull_castMap_sw (h : a = b) (i : ℕ) :
    pull (castMap d h) R i ((hasRank_configurationBundle d b).sw i) =
      (hasRank_configurationBundle d a).sw i := by
  subst h
  exact pull_id _

/-- The bundles for equal numbers of points correspond. -/
theorem nonempty_castFiberMap (d : ℕ) (h : a = b) :
    Nonempty (FiberMap (castMap d h) (configurationBundle d a) (configurationBundle d b)) := by
  subst h
  exact ⟨.id _⟩

end Cast

variable {ε : ℝ} {k m : ℕ}

/-! ### The map -/

variable (k) in
/-- The Ptolemaic epicycles `ecy : Pe(ℝ^d, 2^m) → F(ℝ^d, 2^m)`, `d = k + 1`. -/
def epicycleConf (h0 : 0 < ε) (h1 : ε < 1 / 3) (m : ℕ) :
    C(SphereProduct k m, Conf (k + 1) (2 ^ m)) :=
  ⟨fun y ↦ ⟨sphereEpicyclePoint ε k m y, sphereEpicyclePoint_injective h0 h1 m y⟩,
    (isEmbedding_sphereEpicyclePoint h0.ne' k m).continuous.subtype_mk _⟩

/-- Points of `Pe(ℝ^d, 2^m)` in the same orbit give the same points in a different order. -/
theorem exists_perm_of_orbitProj_eq (ε : ℝ) {y y' : SphereProduct k m}
    (h : orbitProj k m y = orbitProj k m y') : ∃ σ : Equiv.Perm (Fin (2 ^ m)), ∀ i,
      sphereEpicyclePoint ε k m y i = sphereEpicyclePoint ε k m y' (σ i) := by
  obtain ⟨g, rfl⟩ := (orbitProj_eq_iff k m y y').1 h
  refine ⟨(sylowHom m g).symm, fun i ↦ ?_⟩
  rw [← sphereEpicyclePoint_smul ε m g y', Equiv.apply_symm_apply]

theorem factorsThrough_epicycleConf (h0 : 0 < ε) (h1 : ε < 1 / 3) (m : ℕ) :
    Function.FactorsThrough ((proj (k + 1) (2 ^ m)).comp (epicycleConf k h0 h1 m))
      (orbitProj k m) := fun _ _ h ↦ proj_eq_iff.2 (exists_perm_of_orbitProj_eq ε h)

variable (k) in
/-- **The map `ρ_m : Pe(ℝ^d, 2^m)/𝒮_m → F(ℝ^d, 2^m)/𝔖_{2^m}`** induced by the Ptolemaic epicycles,
for `d = k + 1` and `0 < ε < 1/3`. -/
def orbitSphereEpicycles (h0 : 0 < ε) (h1 : ε < 1 / 3) (m : ℕ) :
    C(WreathTower k m, UnorderedEuclidean (k + 1) (2 ^ m)) :=
  (isOpenQuotientMap_orbitProj k m).isQuotientMap.lift _ (factorsThrough_epicycleConf h0 h1 m)

theorem orbitSphereEpicycles_orbitProj (h0 : 0 < ε) (h1 : ε < 1 / 3) (m : ℕ)
    (y : SphereProduct k m) : orbitSphereEpicycles k h0 h1 m (orbitProj k m y) =
      proj (k + 1) (2 ^ m) (epicycleConf k h0 h1 m y) :=
  DFunLike.congr_fun ((isOpenQuotientMap_orbitProj k m).isQuotientMap.lift_comp _
    (factorsThrough_epicycleConf h0 h1 m)) y

/-! ### The homotopy -/

/-- For a map `A` of `ℝ^d` the points `x + A(ecy(y₁)ᵢ)` and `-x + A(ecy(y₂)ᵢ)`. -/
def blockPoint (ε : ℝ) (A : Vec (k + 1) → Vec (k + 1)) (y : SphereProduct k (m + 1))
    (i : Fin (2 ^ (m + 1))) : Vec (k + 1) :=
  Sum.elim (fun j ↦ sphereVec k y.2.2 + A (sphereEpicyclePoint ε k m y.1 j))
    (fun j ↦ -sphereVec k y.2.2 + A (sphereEpicyclePoint ε k m y.2.1 j)) ((blocks m).symm i)

/-- The permutation for points in the same orbit does not depend on the map `A`. -/
theorem exists_perm_blockPoint (ε : ℝ) {y y' : SphereProduct k (m + 1)}
    (h : orbitProj k (m + 1) y = orbitProj k (m + 1) y') :
    ∃ σ : Equiv.Perm (Fin (2 ^ (m + 1))), ∀ A i,
      blockPoint ε A y i = blockPoint ε A y' (σ i) := by
  obtain ⟨y₁, y₂, s⟩ := y
  obtain ⟨y₁', y₂', s'⟩ := y'
  have h' : mk (orbitProj k m y₁, orbitProj k m y₂, s) =
      mk (orbitProj k m y₁', orbitProj k m y₂', s') := h
  rcases mk_eq_mk_iff.1 h' with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
  · obtain ⟨σ, hσ⟩ := exists_perm_of_orbitProj_eq ε h1
    obtain ⟨τ, hτ⟩ := exists_perm_of_orbitProj_eq ε h2
    refine ⟨(blocks m).permCongr (Equiv.sumCongr σ τ), fun A i ↦ ?_⟩
    obtain ⟨j | j, rfl⟩ := (blocks m).surjective i
    · simp only [blockPoint, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
        Sum.map_inl, Sum.elim_inl, hσ]
    · simp only [blockPoint, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
        Sum.map_inr, Sum.elim_inr, hτ]
  · obtain ⟨σ, hσ⟩ := exists_perm_of_orbitProj_eq ε h1
    obtain ⟨τ, hτ⟩ := exists_perm_of_orbitProj_eq ε h2
    have hs : sphereVec k (-s') = -sphereVec k s' := rfl
    refine ⟨(blocks m).permCongr ((Equiv.sumCongr σ τ).trans (Equiv.sumComm _ _)), fun A i ↦ ?_⟩
    obtain ⟨j | j, rfl⟩ := (blocks m).surjective i
    · simp only [blockPoint, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.trans_apply,
        Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumComm_apply, Sum.swap_inl, Sum.elim_inl,
        Sum.elim_inr, hσ, hs]
    · simp only [blockPoint, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.trans_apply,
        Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumComm_apply, Sum.swap_inr, Sum.elim_inl,
        Sum.elim_inr, hτ, hs, neg_neg]

/-- Points of the open unit balls around `s` and `-s` are different. -/
theorem add_ne_neg_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {s v w : V}
    (hs : ‖s‖ = 1) (hv : ‖v‖ < 1) (hw : ‖w‖ < 1) : s + v ≠ -s + w := fun h ↦ by
  have h2 : (2 : ℝ) • s = w - v := by
    rw [two_smul, eq_sub_iff_add_eq, add_assoc, h, add_neg_cancel_left]
  have h3 := congrArg norm h2
  have h4 := norm_sub_le w v
  rw [← h3, norm_smul, hs, Real.norm_two] at h4
  linarith

theorem blockPoint_injective (h0 : 0 < ε) (h1 : ε < 1 / 3) {A : Vec (k + 1) → Vec (k + 1)}
    (hA : Function.Injective A) (hA' : ∀ x, ‖x‖ ≤ 3 / 2 → ‖A x‖ < 1) (y : SphereProduct k (m + 1)) :
    Function.Injective (blockPoint ε A y) := by
  obtain ⟨y₁, y₂, s⟩ := y
  have hn (y : SphereProduct k m) (j) := hA' _ (norm_sphereEpicyclePoint_le h0 h1 m y j)
  have hi (y : SphereProduct k m) := hA.comp (sphereEpicyclePoint_injective h0 h1 m y)
  have hs := norm_sphereVec s
  refine Function.Injective.comp (Function.Injective.sumElim ?_ ?_ ?_) (blocks m).symm.injective
  · exact fun i j h ↦ hi y₁ (add_left_cancel h)
  · exact fun i j h ↦ hi y₂ (add_left_cancel h)
  · exact fun i j ↦ add_ne_neg_add hs (hn _ _) (hn _ _)

variable (k) in
/-- The map `Q_{m+1} → F(ℝ^d, 2^{m+1})/𝔖_{2^{m+1}}`,
`[x, y, s] ↦ {s + σ(ρ_m(x))/2} ∪ {-s + σ(ρ_m(y))/2}`. -/
def squareStep (m : ℕ) (g : C(WreathTower k m, UnorderedEuclidean (k + 1) (2 ^ m))) :
    C(WreathTower k (m + 1), UnorderedEuclidean (k + 1) (2 ^ (m + 1))) :=
  (castMap (k + 1) (by rw [pow_succ, mul_two])).comp
    ((squareMap k (2 ^ m)).comp (WreathSquare.map g))

theorem squareStep_mk (g : C(WreathTower k m, UnorderedEuclidean (k + 1) (2 ^ m)))
    (x y : WreathTower k m) (s : Sphere k) : squareStep k m g (mk (x, y, s)) =
      castMap (k + 1) (by rw [pow_succ, mul_two])
        (spherePairAt k (2 ^ m) (2 ^ m) s (g x, g y)) := by
  change castMap _ _ (squareMap k (2 ^ m) (WreathSquare.map g (mk (x, y, s)))) = _
  rw [map_mk, squareMap_mk]
  rfl

theorem castConf_appendConf (h : 2 ^ m + 2 ^ m = 2 ^ (m + 1)) (s : Sphere k)
    (p q : Conf (k + 1) (2 ^ m)) :
    (castConf h (appendConf (plusMap k) (minusMap k) plusMap_injective minusMap_injective
      plusMap_ne_minusMap (s, p, q))).1 = fun i ↦
        Sum.elim (fun j ↦ sphereVec k s + (2 : ℝ)⁻¹ • Configuration.ballMap (k + 1) (p.1 j))
          (fun j ↦ -sphereVec k s + (2 : ℝ)⁻¹ • Configuration.ballMap (k + 1) (q.1 j))
          ((blocks m).symm i) := funext fun i ↦ by
  obtain ⟨j | j, rfl⟩ := (blocks m).surjective i
  · rw [Equiv.symm_apply_apply]
    exact appendConf_castAdd (plusMap k) (minusMap k) plusMap_injective minusMap_injective
      plusMap_ne_minusMap s p q j
  · rw [Equiv.symm_apply_apply]
    exact appendConf_natAdd (plusMap k) (minusMap k) plusMap_injective minusMap_injective
      plusMap_ne_minusMap s p q j

/-- The points `x + σ(ecy(y₁)ᵢ)/2` and `-x + σ(ecy(y₂)ᵢ)/2`. -/
def halfPoint (ε : ℝ) (y : SphereProduct k (m + 1)) (i : Fin (2 ^ (m + 1))) : Vec (k + 1) :=
  blockPoint ε (fun x ↦ (2 : ℝ)⁻¹ • Configuration.ballMap (k + 1) x) y i

theorem continuous_halfPoint (h0 : 0 < ε) : Continuous (halfPoint (k := k) (m := m) ε) := by
  have hp := (isEmbedding_sphereEpicyclePoint h0.ne' k m).continuous
  have hs : Continuous (sphereVec k) := continuous_subtype_val
  refine continuous_pi fun i ↦ ?_
  obtain ⟨j | j, rfl⟩ := (blocks m).surjective i
  · simp only [halfPoint, blockPoint, Equiv.symm_apply_apply, Sum.elim_inl]
    have h : Continuous fun y : SphereProduct k (m + 1) ↦
        Configuration.ballMap (k + 1) (sphereEpicyclePoint ε k m y.1 j) :=
      (Configuration.ballMap (k + 1)).continuous.comp
        ((continuous_apply j).comp (hp.comp continuous_fst))
    exact (hs.comp (continuous_snd.comp continuous_snd)).add (h.const_smul (2 : ℝ)⁻¹)
  · simp only [halfPoint, blockPoint, Equiv.symm_apply_apply, Sum.elim_inr]
    have h : Continuous fun y : SphereProduct k (m + 1) ↦
        Configuration.ballMap (k + 1) (sphereEpicyclePoint ε k m y.2.1 j) :=
      (Configuration.ballMap (k + 1)).continuous.comp
        ((continuous_apply j).comp (hp.comp (continuous_fst.comp continuous_snd)))
    exact (hs.comp (continuous_snd.comp continuous_snd)).neg.add (h.const_smul (2 : ℝ)⁻¹)

theorem halfPoint_injective (h0 : 0 < ε) (h1 : ε < 1 / 3) (y : SphereProduct k (m + 1)) :
    Function.Injective (halfPoint ε y) := by
  refine blockPoint_injective h0 h1 (fun x x' h ↦ ballMap_injective
    (smul_right_injective _ (by norm_num) h)) (fun x _ ↦ ?_) y
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have := norm_ballMap_lt x
  linarith

variable (k) in
/-- The configurations of the points `±x + σ(ecy(yₗ)ᵢ)/2`. -/
def halfConf (h0 : 0 < ε) (h1 : ε < 1 / 3) (m : ℕ) :
    C(SphereProduct k (m + 1), Conf (k + 1) (2 ^ (m + 1))) :=
  ⟨fun y ↦ ⟨halfPoint ε y, halfPoint_injective h0 h1 y⟩, (continuous_halfPoint h0).subtype_mk _⟩

variable (k) in
/-- **The recursion for the maps `ρ_m` up to homotopy.** -/
theorem orbitSphereEpicycles_homotopic (h0 : 0 < ε) (h1 : ε < 1 / 3) (m : ℕ) :
    (orbitSphereEpicycles k h0 h1 (m + 1)).Homotopic
      (squareStep k m (orbitSphereEpicycles k h0 h1 m)) := by
  have hinj (t : unitInterval) : Function.Injective fun x : Vec (k + 1) ↦
      ((1 - (t : ℝ)) * ε) • x + ((t : ℝ) * 2⁻¹) • Configuration.ballMap (k + 1) x := by
    have ht0 := t.2.1
    have ht1 := t.2.2
    refine add_smul_ballMap_injective (mul_nonneg (by linarith) h0.le) (by positivity) ?_
    rcases ht0.eq_or_lt with h | h
    · rw [← h]
      linarith
    · have := mul_nonneg (sub_nonneg.2 ht1) h0.le
      linarith
  have hnorm (t : unitInterval) (x : Vec (k + 1)) (hx : ‖x‖ ≤ 3 / 2) :
      ‖((1 - (t : ℝ)) * ε) • x + ((t : ℝ) * 2⁻¹) • Configuration.ballMap (k + 1) x‖ < 1 := by
    have ht0 := t.2.1
    have ht1 := sub_nonneg.2 t.2.2
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg ht1 h0.le),
      Real.norm_of_nonneg (by positivity)]
    have h2 : (1 - (t : ℝ)) * ε * ‖x‖ ≤ (1 - (t : ℝ)) * (1 / 2) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg x]) ht1
    have h3 : (t : ℝ) * 2⁻¹ * ‖Configuration.ballMap (k + 1) x‖ ≤ t * 2⁻¹ :=
      mul_le_of_le_one_right (by positivity) (norm_ballMap_lt x).le
    linarith
  have hF₀ (y : SphereProduct k (m + 1)) : (epicycleConf k h0 h1 (m + 1) y).1 =
      blockPoint ε (fun x ↦ ε • x) y := funext fun i ↦ by
    obtain ⟨y₁, y₂, s, rfl⟩ := exists_join_eq y
    obtain ⟨j | j, rfl⟩ := (blocks m).surjective i
    · simp only [blockPoint, Equiv.symm_apply_apply, Sum.elim_inl]
      exact sphereEpicyclePoint_inl y₁ y₂ s j
    · simp only [blockPoint, Equiv.symm_apply_apply, Sum.elim_inr]
      exact sphereEpicyclePoint_inr y₁ y₂ s j
  refine homotopic_of_line (isOpenQuotientMap_orbitProj k (m + 1)) (epicycleConf k h0 h1 (m + 1))
    (halfConf k h0 h1 m)
    (orbitSphereEpicycles_orbitProj h0 h1 (m + 1)) (fun y ↦ ?_) (fun t y ↦ ?_) fun y y' h ↦ ?_
  · obtain ⟨y₁, y₂, s, rfl⟩ := exists_join_eq y
    refine (squareStep_mk _ (orbitProj k m y₁) (orbitProj k m y₂) s).trans ?_
    rw [orbitSphereEpicycles_orbitProj, orbitSphereEpicycles_orbitProj, spherePairAt_proj,
      castMap_proj]
    exact congrArg _ (Subtype.ext (castConf_appendConf _ s _ _))
  · have h : (fun i ↦ (1 - (t : ℝ)) • (epicycleConf k h0 h1 (m + 1) y).1 i +
        (t : ℝ) • (halfConf k h0 h1 m y).1 i) = blockPoint ε (fun x ↦ ((1 - (t : ℝ)) * ε) • x +
          ((t : ℝ) * 2⁻¹) • Configuration.ballMap (k + 1) x) y := by
      funext i
      rw [hF₀]
      change (1 - (t : ℝ)) • blockPoint ε _ y i + (t : ℝ) • halfPoint ε y i = _
      obtain ⟨j | j, rfl⟩ := (blocks m).surjective i
      · simp only [halfPoint, blockPoint, Equiv.symm_apply_apply, Sum.elim_inl]
        module
      · simp only [halfPoint, blockPoint, Equiv.symm_apply_apply, Sum.elim_inr]
        module
    rw [h]
    exact blockPoint_injective h0 h1 (hinj t) (hnorm t) y
  · obtain ⟨σ, hσ⟩ := exists_perm_blockPoint ε h
    refine ⟨σ, fun i ↦ ⟨?_, hσ (fun x ↦ (2 : ℝ)⁻¹ • Configuration.ballMap (k + 1) x) i⟩⟩
    rw [hF₀, hF₀]
    exact hσ _ i

/-! ### The bundles -/

/-- The maps `[x, y, s] ↦ [g(x), g(y), s]` for homotopic maps `g` are homotopic. -/
theorem homotopic_wreathSquare_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (h : f.Homotopic g) :
    (WreathSquare.map (k := k) f).Homotopic (WreathSquare.map g) := by
  obtain ⟨H⟩ := h
  let q : C(unitInterval × Cover X k, unitInterval × WreathSquare X k) :=
    (ContinuousMap.id unitInterval).prodMap mk
  have hq : IsOpenQuotientMap q := IsOpenQuotientMap.id.prodMap isOpenQuotientMap_mk
  let G : C(unitInterval × Cover X k, WreathSquare Y k) := mk.comp
    (⟨fun z ↦ ((H (z.1, z.2.1), H (z.1, z.2.2.1), z.2.2.2) : Y × Y × Sphere k), by
      change Continuous fun z : unitInterval × (X × X × Sphere k) ↦
        ((H (z.1, z.2.1), H (z.1, z.2.2.1), z.2.2.2) : Y × Y × Sphere k)
      fun_prop⟩ : C(unitInterval × Cover X k, Cover Y k))
  have hG : Function.FactorsThrough G q := fun ⟨t, z⟩ ⟨t', z'⟩ h ↦ by
    obtain rfl : t = t' := congrArg Prod.fst h
    rcases mk_eq_mk_iff_smul.1 (congrArg Prod.snd h) with h | h
    · rw [show z = z' from h]
    · rw [show z = (-1 : ℤˣ) • z' from h]
      exact mk_swap _ _ _
  have hL (t : unitInterval) (z : Cover X k) : hq.isQuotientMap.lift G hG (t, mk z) = G (t, z) :=
    DFunLike.congr_fun (hq.isQuotientMap.lift_comp G hG) (t, z)
  refine ⟨⟨hq.isQuotientMap.lift G hG, fun z ↦ ?_, fun z ↦ ?_⟩⟩
  · obtain ⟨x, y, s, rfl⟩ := exists_mk z
    refine (hL 0 (x, y, s)).trans (.trans ?_ (map_mk f x y s).symm)
    change mk (H (0, x), H (0, y), s) = _
    rw [H.apply_zero, H.apply_zero]
  · obtain ⟨x, y, s, rfl⟩ := exists_mk z
    refine (hL 1 (x, y, s)).trans (.trans ?_ (map_mk g x y s).symm)
    change mk (H (1, x), H (1, y), s) = _
    rw [H.apply_one, H.apply_one]

variable (k) in
/-- **The pullback of `ξ_{ℝ^d,2^m}` to `Q_m`**: a map homotopic to `ρ_m` is covered by a map of
`WreathTower.bundle k m` to `ξ_{ℝ^d,2^m}`. -/
theorem exists_fiberMap_orbitSphereEpicycles (h0 : 0 < ε) (h1 : ε < 1 / 3) (m : ℕ) :
    ∃ g : C(WreathTower k m, UnorderedEuclidean (k + 1) (2 ^ m)),
      (orbitSphereEpicycles k h0 h1 m).Homotopic g ∧
        Nonempty (FiberMap g (bundle k m) (configurationBundle (k + 1) (2 ^ m))) := by
  induction m with
  | zero =>
    obtain ⟨g, hg⟩ := exists_fiberMap_bundle k 0
    refine ⟨g, ?_, hg⟩
    have : Subsingleton (SphereProduct k 0) := inferInstanceAs (Subsingleton PUnit)
    have : Subsingleton (Fin (2 ^ 0)) := inferInstanceAs (Subsingleton (Fin 1))
    obtain ⟨p, hp⟩ := (isOpenQuotientMap_proj (k + 1) (2 ^ 0)).surjective (g default)
    refine homotopic_of_line (isOpenQuotientMap_orbitProj k 0) (epicycleConf k h0 h1 0) (.const _ p)
      (orbitSphereEpicycles_orbitProj h0 h1 0) (fun y ↦ ?_)
      (fun t y ↦ Function.injective_of_subsingleton _)
      fun y y' _ ↦ ⟨1, fun i ↦ ⟨by rw [Subsingleton.elim y y']; rfl, rfl⟩⟩
    exact (congrArg g (Subsingleton.elim _ _)).trans hp.symm
  | succ m ih =>
    obtain ⟨g, hg, ⟨φ⟩⟩ := ih
    obtain ⟨ψ⟩ := nonempty_castFiberMap (k + 1) (a := 2 ^ m + 2 ^ m) (b := 2 ^ (m + 1))
      (by rw [pow_succ, mul_two])
    refine ⟨squareStep k m g, (orbitSphereEpicycles_homotopic k h0 h1 m).trans ?_,
      ⟨ψ.comp ((squareFiberMap k (2 ^ m)).comp (wreathMap φ (.id _) fun _ ↦ rfl))⟩⟩
    exact .comp (.refl _) (.comp (.refl _) (homotopic_wreathSquare_map hg))

/-- **The pullback of the classes** of `ξ_{ℝ^d,2^m}` along `ρ_m` are the classes of the bundle over
`Q_m`. -/
theorem pull_orbitSphereEpicycles_sw (h0 : 0 < ε) (h1 : ε < 1 / 3) (m i : ℕ) :
    pull (orbitSphereEpicycles k h0 h1 m) R i
      ((hasRank_configurationBundle (k + 1) (2 ^ m)).sw i) = (hasRank_bundle k m).sw i := by
  obtain ⟨g, hg, ⟨φ⟩⟩ := exists_fiberMap_orbitSphereEpicycles k h0 h1 m
  rw [Postnikov.pull_homotopic hg]
  exact HasRank.pull_sw _ _ φ i

/-! ### The restriction to a fibre -/

variable (k) in
/-- The map `μ_s` for `2^m` and `2^m` points, with values in the configurations of `2^{m+1}` points.
-/
def halfMap (m : ℕ) (s : Sphere k) :
    C(UnorderedEuclidean (k + 1) (2 ^ m) × UnorderedEuclidean (k + 1) (2 ^ m),
      UnorderedEuclidean (k + 1) (2 ^ (m + 1))) :=
  (castMap (k + 1) (by rw [pow_succ, mul_two])).comp (spherePairAt k (2 ^ m) (2 ^ m) s)

variable (k) in
/-- The inclusion `Q_m × Q_m → Q_{m+1}`, `(x, y) ↦ [x, y, s]`. -/
def towerFibre (m : ℕ) (s : Sphere k) :
    C(WreathTower k m × WreathTower k m, WreathTower k (m + 1)) := fibre (WreathTower k m) s

theorem squareStep_comp_towerFibre (g : C(WreathTower k m, UnorderedEuclidean (k + 1) (2 ^ m)))
    (s : Sphere k) :
    (squareStep k m g).comp (towerFibre k m s) = (halfMap k m s).comp (g.prodMap g) :=
  ContinuousMap.ext fun z ↦ squareStep_mk g z.1 z.2 s

/-- If `f` and `g` are injective in cohomology in degrees `≤ n`, then so is `f × g` in degree `n`.
-/
theorem injective_pull_prodMap {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y'] {n : ℕ} (hX : ∀ p, Module.Finite F (H X p))
    (hY' : ∀ p, Module.Finite F (H Y' p)) (f : C(X, X')) (g : C(Y, Y'))
    (hf : ∀ p ≤ n, Function.Injective (pull f R p))
    (hg : ∀ p ≤ n, Function.Injective (pull g R p)) :
    Function.Injective (pull (f.prodMap g) R n) := by
  have h1 : f.prodMap g = (f.prodMap (.id Y')).comp ((ContinuousMap.prodSwap.comp
      (g.prodMap (.id X))).comp ContinuousMap.prodSwap) := ContinuousMap.ext fun _ ↦ rfl
  have hs {A B : Type} [TopologicalSpace A] [TopologicalSpace B] :
      Function.Injective (pull (.prodSwap : C(A × B, B × A)) R n) :=
    Function.LeftInverse.injective (g := pull (.prodSwap : C(B × A, A × B)) R n) fun x ↦ by
      rw [← pull_comp]
      exact pull_id x
  intro x y hxy
  rw [h1, pull_comp, pull_comp, pull_comp, pull_comp, pull_comp, pull_comp] at hxy
  exact injective_pull_prodMap_id hY' f hf (hs (injective_pull_prodMap_id hX g hg (hs hxy)))

/-! ### The induction step -/

/-- **The kernel of `ρ_{m+1}`.** If `ρ_m` is injective in cohomology in degrees `≤ i`, then a class
of degree `i` in the kernel of `ρ_{m+1}^*` restricts to zero along `μ_s`. -/
theorem pull_halfMap_eq_zero (h0 : 0 < ε) (h1 : ε < 1 / 3) (m : ℕ) {i : ℕ}
    (hρ : ∀ p ≤ i, Function.Injective (pull (orbitSphereEpicycles k h0 h1 m) R p))
    {x : H (UnorderedEuclidean (k + 1) (2 ^ (m + 1))) i}
    (hx : pull (orbitSphereEpicycles k h0 h1 (m + 1)) R i x = 0) (s : Sphere k) :
    pull (halfMap k m s) R i x = 0 := by
  obtain ⟨N, hN⟩ : ∃ N, 2 ^ m = N + 1 := ⟨2 ^ m - 1, by have := Nat.one_le_two_pow (n := m); omega⟩
  have hfin (p : ℕ) : Module.Finite F (H (UnorderedEuclidean (k + 1) (2 ^ m)) p) := by
    rw [hN]
    exact ConfigurationCells.finite_unordered (k + 1) N p
  refine injective_pull_prodMap (finite_cohomology k m) hfin _ _ hρ hρ (.trans ?_ (map_zero _).symm)
  rw [← pull_comp, ← squareStep_comp_towerFibre, pull_comp,
    ← Postnikov.pull_homotopic (orbitSphereEpicycles_homotopic k h0 h1 m), hx, map_zero]

/-- **The class of degree `2^{m+1} - 1`** of `ξ_{ℝ^d,2^{m+1}}` restricts to zero along `μ_s`. -/
theorem pull_halfMap_sw (m : ℕ) (s : Sphere k) :
    pull (halfMap k m s) R (2 ^ (m + 1) - 1)
      ((hasRank_configurationBundle (k + 1) (2 ^ (m + 1))).sw (2 ^ (m + 1) - 1)) = 0 := by
  rw [halfMap, pull_comp, pull_castMap_sw]
  exact pull_spherePairAt_sw k s Nat.one_le_two_pow Nat.one_le_two_pow (by rw [pow_succ]; omega)

end TopComb.ConfigurationRestriction
