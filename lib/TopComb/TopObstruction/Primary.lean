module

public import TopComb.TopObstruction.Cochain
public import TopComb.TopObstruction.Facet
public import TopComb.TopObstruction.Generic

@[expose] public section

/-!
# The obstruction cochain of a generic map is a coboundary

Steps 5 and 6 of the proof of Özaydin's theorem in arXiv:1605.05141, §3.2. For generic
equivariant vertex values `y` (`exists_generic`) and a direction `w` fixed by a subgroup `P`, the
ray cochain `rayCochain b K y w` is `P`-equivariant for the character `chiDet ρ = sign det ρ`
(`isEqv_rayCochain`), and its coboundary is the orientation cochain `obsTerm b K y`, which is the
obstruction cochain of the simplexwise linear map (`obs_linMap`) on the ordered top faces
(`cobdry_rayCochain`).

* `chiDet ρ`: the character `g ↦ sign det (ρ g)`;
* `FaceTuple K x`: `x` enumerates distinct vertices of a face of `K`;
* `rayCochain`, `obsTerm`: the ray and orientation cochains, zero on tuples that are not faces.
-/

noncomputable section

open Finset

namespace TopComb.TopObstruction

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
  (b : Module.Basis (Fin (m + 1)) ℝ V) {U : Type*} {G : Type*} [Group G] [MulAction G U]

private theorem det_ne_zero_of_equiv [FiniteDimensional ℝ V] (e : V ≃L[ℝ] V) :
    LinearMap.det ((e : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0 :=
  (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero

/-- The character `g ↦ sign det (ρ g)`. -/
def chiDet [FiniteDimensional ℝ V] (ρ : G →* (V ≃L[ℝ] V)) : G →* ℤˣ where
  toFun g := if 0 < LinearMap.det ((ρ g : V →L[ℝ] V) : V →ₗ[ℝ] V) then 1 else -1
  map_one' := by
    have h : ((ρ 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) = LinearMap.id := by
      rw [map_one]
      rfl
    rw [h, LinearMap.det_id]
    exact ite_eq_left one_pos
  map_mul' g h := by
    have hm : LinearMap.det ((ρ (g * h) : V →L[ℝ] V) : V →ₗ[ℝ] V) =
        LinearMap.det ((ρ g : V →L[ℝ] V) : V →ₗ[ℝ] V) *
          LinearMap.det ((ρ h : V →L[ℝ] V) : V →ₗ[ℝ] V) := by
      rw [← LinearMap.det_comp, map_mul]
      rfl
    rw [hm]
    rcases (det_ne_zero_of_equiv (ρ g)).lt_or_gt with h1 | h1 <;>
      rcases (det_ne_zero_of_equiv (ρ h)).lt_or_gt with h2 | h2
    · rw [ite_eq_left (mul_pos_of_neg_of_neg h1 h2), ite_eq_right (not_lt.2 h1.le),
        ite_eq_right (not_lt.2 h2.le)]
      simp
    · rw [ite_eq_right (not_lt.2 (mul_neg_of_neg_of_pos h1 h2).le),
        ite_eq_right (not_lt.2 h1.le), ite_eq_left h2]
      simp
    · rw [ite_eq_right (not_lt.2 (mul_neg_of_pos_of_neg h1 h2).le), ite_eq_left h1,
        ite_eq_right (not_lt.2 h2.le)]
      simp
    · rw [ite_eq_left (mul_pos h1 h2), ite_eq_left h1, ite_eq_left h2]
      simp

theorem coe_chiDet [FiniteDimensional ℝ V] (ρ : G →* (V ≃L[ℝ] V)) (g : G) :
    ((chiDet ρ g : ℤˣ) : ℤ) =
      (SignType.sign (LinearMap.det ((ρ g : V →L[ℝ] V) : V →ₗ[ℝ] V)) : ℤ) := by
  change ((if 0 < LinearMap.det ((ρ g : V →L[ℝ] V) : V →ₗ[ℝ] V) then 1 else -1 : ℤˣ) : ℤ) = _
  rcases (det_ne_zero_of_equiv (ρ g)).lt_or_gt with h | h
  · rw [ite_eq_right (not_lt.2 h.le), sign_neg h]
    simp
  · rw [ite_eq_left h, sign_pos h]
    simp

/-- `x` enumerates distinct vertices of a face of `K`. -/
def FaceTuple (K : Set (Finset U)) {k : ℕ} (x : Fin k → U) : Prop :=
  Function.Injective x ∧ ∃ c ∈ K, ∀ i, x i ∈ c

theorem FaceTuple.smul {K : Set (Finset U)} (hK : AKS.FreeCx G K) {k : ℕ} {x : Fin k → U}
    (hx : FaceTuple K x) (g : G) : FaceTuple K fun i => g • x i := by
  obtain ⟨hinj, c, hc, hxc⟩ := hx
  refine ⟨fun i j h => hinj (smul_left_cancel g h), AKS.fAct g c, hK.inv g c hc, fun i => ?_⟩
  rw [AKS.mem_fAct, inv_smul_smul]
  exact hxc i

theorem faceTuple_smul_iff {K : Set (Finset U)} (hK : AKS.FreeCx G K) {k : ℕ} {x : Fin k → U}
    (g : G) : FaceTuple K (fun i => g • x i) ↔ FaceTuple K x := by
  refine ⟨fun h => ?_, fun h => h.smul hK g⟩
  have := h.smul hK g⁻¹
  simpa using this

variable [FiniteDimensional ℝ V]

open scoped Classical in
/-- The ray cochain of `y` and `w`, zero on tuples that are not faces of `K`. -/
def rayCochain (K : Set (Finset U)) (y : U → V) (w : V) (z : Fin (m + 1) → U) : ℤ :=
  if FaceTuple K z then ray b y w z else 0

open scoped Classical in
/-- The orientation cochain `[0 ∈ int (y ∘ x)] · sign hdet b (y ∘ x)` on faces of `K`. -/
def obsTerm (K : Set (Finset U)) (y : U → V) (x : Fin (m + 2) → U) : ℤ :=
  if FaceTuple K x then
    (if Inside (fun i => y (x i)) then (SignType.sign (hdet b fun i => y (x i)) : ℤ) else 0)
  else 0

theorem ray_smul (ρ : G →* (V ≃L[ℝ] V)) {y : U → V} (hy : ∀ (g : G) u, y (g • u) = ρ g (y u))
    {w : V} {g : G} (hg : ρ g w = w) (z : Fin (m + 1) → U) :
    ray b y w (fun i => g • z i) = (chiDet ρ g : ℤ) * ray b y w z := by
  classical
  have hQ : (fun i => y (g • z i)) = fun i => ρ g (y (z i)) := funext fun i => hy g (z i)
  have hhit : RayHits w (fun i => y (g • z i)) ↔ RayHits w (fun i => y (z i)) := by
    rw [hQ]
    constructor
    · rintro ⟨t, ht, μ, hμ, hμ1, hμY⟩
      refine ⟨t, ht, μ, hμ, hμ1, (ρ g).injective ?_⟩
      rw [map_sum, map_smul, hg]
      simpa only [map_smul] using hμY
    · rintro ⟨t, ht, μ, hμ, hμ1, hμY⟩
      refine ⟨t, ht, μ, hμ, hμ1, ?_⟩
      have := congrArg (ρ g) hμY
      rw [map_sum, map_smul, hg] at this
      simpa only [map_smul] using this
  have hdet : rdet b w (fun i => y (g • z i)) =
      LinearMap.det ((ρ g : V →L[ℝ] V) : V →ₗ[ℝ] V) * rdet b w (fun i => y (z i)) := by
    rw [hQ]
    conv_lhs => rw [← hg]
    exact rdet_comp_linear b _ w _
  unfold ray
  by_cases h : RayHits w (fun i => y (z i))
  · rw [ite_eq_left (hhit.2 h), ite_eq_left h, hdet, sign_mul, SignType.coe_mul, coe_chiDet]
    ring
  · rw [ite_eq_right (fun h' => h (hhit.1 h')), ite_eq_right h, mul_zero]

/-- For vertex values `y` that are `ρ`-equivariant and a vector `w` fixed by the subgroup `P`, the
ray cochain is `χ`-equivariant on `P`, where `χ g` is the sign of `det (ρ g)` (`chiDet`). -/
theorem isEqv_rayCochain (ρ : G →* (V ≃L[ℝ] V)) {K : Set (Finset U)} (hK : AKS.FreeCx G K)
    {y : U → V} (hy : ∀ (g : G) u, y (g • u) = ρ g (y u)) {w : V} {P : Subgroup G}
    (hw : ∀ g ∈ P, ρ g w = w) : IsEqv P (chiDet ρ) (rayCochain b K y w) := by
  intro g hg z
  unfold rayCochain
  by_cases h : FaceTuple K z
  · rw [ite_eq_left ((faceTuple_smul_iff hK g).2 h), ite_eq_left h, ray_smul b ρ hy (hw g hg)]
  · rw [ite_eq_right (fun h' => h ((faceTuple_smul_iff hK g).1 h')), ite_eq_right h, mul_zero]

/-- For `ρ`-equivariant vertex values `y`, the orientation cochain `obsTerm` is `χ`-equivariant
on all of `G`, where `χ g` is the sign of `det (ρ g)` (`chiDet`). -/
theorem isEqv_obsTerm (ρ : G →* (V ≃L[ℝ] V)) {K : Set (Finset U)} (hK : AKS.FreeCx G K)
    {y : U → V} (hy : ∀ (g : G) u, y (g • u) = ρ g (y u)) :
    IsEqv ⊤ (chiDet ρ) (obsTerm b K y) := by
  intro g _ x
  have hY : (fun i => y (g • x i)) = fun i => ρ g (y (x i)) := funext fun i => hy g (x i)
  have hin : Inside (fun i => y (g • x i)) ↔ Inside (fun i => y (x i)) := by
    rw [hY]
    constructor
    · rintro ⟨α, hα, hα1, hαY⟩
      refine ⟨α, hα, hα1, (ρ g).injective ?_⟩
      rw [map_sum, map_zero]
      simpa only [map_smul] using hαY
    · rintro ⟨α, hα, hα1, hαY⟩
      refine ⟨α, hα, hα1, ?_⟩
      have := congrArg (ρ g) hαY
      rw [map_sum, map_zero] at this
      simpa only [map_smul] using this
  unfold obsTerm
  by_cases h : FaceTuple K x
  · rw [ite_eq_left ((faceTuple_smul_iff hK g).2 h), ite_eq_left h]
    by_cases hi : Inside (fun i => y (x i))
    · rw [ite_eq_left (hin.2 hi), ite_eq_left hi, hY,
        show (hdet b fun i => (ρ g) (y (x i))) = LinearMap.det ((ρ g : V →L[ℝ] V) : V →ₗ[ℝ] V) *
          hdet b (fun i => y (x i)) from hdet_comp_linear b _ _, sign_mul, SignType.coe_mul,
        coe_chiDet]
    · rw [ite_eq_right (fun h' => hi (hin.1 h')), ite_eq_right hi, mul_zero]
  · rw [ite_eq_right (fun h' => h ((faceTuple_smul_iff hK g).1 h')), ite_eq_right h, mul_zero]

omit [FiniteDimensional ℝ V] in
/-- **The facet identity for generic vertex values**: on an ordered top face, the coboundary of
the ray cochain is the orientation cochain. -/
theorem cobdry_rayCochain {K : Set (Finset U)} {y : U → V}
    (hlin : ∀ c ∈ K, ∀ (x : Fin (m + 1) → U), Function.Injective x → (∀ i, x i ∈ c) →
      LinearIndependent ℝ fun i => y (x i))
    (haff : ∀ c ∈ K, ∀ x : Fin (m + 2) → U, Function.Injective x → (∀ i, x i ∈ c) →
      hdet b (fun i => y (x i)) ≠ 0)
    {w : V} (hw : w ≠ 0)
    (hray : ∀ c ∈ K, ∀ x : Fin m → U, Function.Injective x → (∀ i, x i ∈ c) →
      LinearIndependent ℝ (Fin.snoc (fun i => y (x i)) w : Fin (m + 1) → V))
    {x : Fin (m + 2) → U} (hx : FaceTuple K x) :
    cobdry (rayCochain b K y w) x = obsTerm b K y x := by
  classical
  obtain ⟨hinj, c, hc, hxc⟩ := hx
  have hfacet : ∀ j : Fin (m + 2), FaceTuple K (x ∘ j.succAbove) :=
    fun j => ⟨hinj.comp (Fin.succAbove_right_injective), c, hc, fun i => hxc _⟩
  have hY := haff c hc x hinj hxc
  set Y : Fin (m + 2) → V := fun i => y (x i) with hYdef
  -- `0` is not on the boundary
  have h1 : ∀ α : Fin (m + 2) → ℝ, (∀ i, 0 ≤ α i) → ∑ i, α i = 1 → ∑ i, α i • Y i = 0 →
      ∀ i, 0 < α i := by
    intro α hα hα1 hαY i
    refine lt_of_le_of_ne (hα i) fun h0 => ?_
    have hli := hlin c hc (x ∘ i.succAbove) (hinj.comp Fin.succAbove_right_injective)
      fun l => hxc _
    rw [Fin.sum_univ_succAbove _ i, ← h0, zero_smul, zero_add] at hαY
    have hz := Fintype.linearIndependent_iff.1 hli (fun l => α (i.succAbove l)) hαY
    rw [Fin.sum_univ_succAbove _ i, ← h0, zero_add] at hα1
    simp [hz] at hα1
  -- the ray misses the faces of codimension two
  have h2 : ∀ t : ℝ, 0 < t → ∀ α : Fin (m + 2) → ℝ, (∀ i, 0 ≤ α i) → ∑ i, α i = 1 →
      ∑ i, α i • Y i = t • w → ∀ i j, i ≠ j → α i = 0 → α j ≠ 0 := by
    intro t ht α _ _ hαY i j hij hi hj
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
    let x' : Fin m → U := fun l => x (i.succAbove (j'.succAbove l))
    have hli := hray c hc x'
      ((hinj.comp Fin.succAbove_right_injective).comp Fin.succAbove_right_injective)
      fun l => hxc _
    rw [Fin.sum_univ_succAbove _ i, hi, zero_smul, zero_add, Fin.sum_univ_succAbove _ j', hj,
      zero_smul, zero_add] at hαY
    have hsum : ∑ l : Fin (m + 1),
        (Fin.snoc (fun l => α (i.succAbove (j'.succAbove l))) (-t) : Fin (m + 1) → ℝ) l •
          (Fin.snoc (fun l => y (x' l)) w : Fin (m + 1) → V) l = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, x']
      rw [hαY]
      simp
    have := Fintype.linearIndependent_iff.1 hli _ hsum (Fin.last m)
    simp only [Fin.snoc_last, neg_eq_zero] at this
    exact ht.ne' this
  have hfi := facet_identity b Y hY hw h1 h2
  unfold obsTerm
  rw [ite_eq_left ⟨hinj, c, hc, hxc⟩, hfi]
  unfold cobdry rayCochain
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ite_eq_left (hfacet j)]
  rfl

end TopComb.TopObstruction
