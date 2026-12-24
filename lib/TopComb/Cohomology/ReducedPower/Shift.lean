module

public import TopComb.Cohomology.ReducedPower.Systems
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Module.Projective

@[expose] public section

/-!
# Linear operations on cochains and cocycles

For a simplicial module `V` and a cosimplicial module `M` the linear maps `V m → M m` form the
cosimplicial module `ReducedPower.hom V M`. With `V = ReducedPower.cochains F k`, the `k`-cochains
of the standard simplices, its cohomology vanishes (`ReducedPower.exactAt_hom_cochains`): the
homotopy `b ↦ b · 1[ε(μ 0) = 1]` contracts the cochains, and the prism operator turns it into a
contraction of the operations. The exact sequences `0 → Zᵏ → Cᵏ → Zᵏ⁺¹ → 0` of cocycles and
cochains of the simplices therefore shift the degree:

* `ReducedPower.concentrated_hom_cocycles`: if the cohomology of `M` is concentrated in degree `n`,
  then the cohomology of `ReducedPower.hom (ReducedPower.cocycles F k) M` is concentrated in degree
  `k + n`.
-/

noncomputable section

open Finset

namespace TopComb.ReducedPower

section Hom

variable {F : Type} [CommRing F]

/-- **The cosimplicial module of linear maps** `V m → M m`. -/
abbrev hom (V : SimplicialModule F) (M : CosimplicialModule F) : CosimplicialModule F where
  obj m := V.obj m →ₗ[F] M.obj m
  map f :=
    { toFun := fun φ => M.map f ∘ₗ φ ∘ₗ V.map f
      map_add' := fun φ ψ => LinearMap.ext fun x => map_add (M.map f) _ _
      map_smul' := fun r φ => LinearMap.ext fun x => map_smul (M.map f) _ _ }
  map_id φ := LinearMap.ext fun x => by
    change M.map OrderHom.id (φ (V.map OrderHom.id x)) = φ x
    rw [M.map_id, V.map_id]
  map_comp f g φ := LinearMap.ext fun x => by
    change M.map (f.comp g) (φ (V.map (f.comp g) x)) = M.map f (M.map g (φ (V.map g (V.map f x))))
    rw [M.map_comp, V.map_comp]

variable {V : SimplicialModule F} {M : CosimplicialModule F}

theorem hom_map_apply {m n : ℕ} (f : Cell m n) (φ : V.obj m →ₗ[F] M.obj m) (x : V.obj n) :
    ((hom V M).map f φ : V.obj n →ₗ[F] M.obj n) x = M.map f (φ (V.map f x)) :=
  rfl

theorem hom_d_apply {m : ℕ} (φ : V.obj m →ₗ[F] M.obj m) (x : V.obj (m + 1)) :
    ((hom V M).d m φ : V.obj (m + 1) →ₗ[F] M.obj (m + 1)) x =
      ∑ j ∈ range (m + 2), (-1 : F) ^ j • M.map (face m j) (φ (V.map (face m j) x)) := by
  have h := congrArg (fun ψ : V.obj (m + 1) →ₗ[F] M.obj (m + 1) => ψ x)
    ((hom V M).d_apply (m := m) φ)
  refine h.trans ((LinearMap.sum_apply _ _ _).trans (sum_congr rfl fun j _ => rfl))

variable (F) in
/-- **The cochains of the standard simplices**: `k`-cochains on the cells of dimension `k`. -/
abbrev cochains (k : ℕ) : SimplicialModule F where
  obj m := Cell k m → F
  map f := LinearMap.funLeft F F fun μ => f.comp μ
  map_id _ := rfl
  map_comp _ _ _ := rfl

theorem cochains_map_apply {k m n : ℕ} (f : Cell m n) (c : Cell k n → F) (μ : Cell k m) :
    ((cochains F k).map f c : Cell k m → F) μ = c (f.comp μ) :=
  rfl

variable (F) in
/-- **The coboundary of cochains** of the standard simplices. -/
def cochainD (k m : ℕ) : (Cell k m → F) →ₗ[F] (Cell (k + 1) m → F) where
  toFun c μ := ∑ j ∈ range (k + 2), (-1 : F) ^ j * c (μ.comp (face k j))
  map_add' c c' := funext fun μ => by
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' r c := funext fun μ => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem cochainD_apply {k m : ℕ} (c : Cell k m → F) (μ : Cell (k + 1) m) :
    cochainD F k m c μ = ∑ j ∈ range (k + 2), (-1 : F) ^ j * c (μ.comp (face k j)) :=
  rfl

theorem cochainD_map {k m n : ℕ} (f : Cell m n) (c : Cell k n → F) :
    cochainD F k m ((cochains F k).map f c) = (cochains F (k + 1)).map f (cochainD F k n c) :=
  rfl

theorem cochainD_cochainD {k m : ℕ} (c : Cell k m → F) :
    cochainD F (k + 1) m (cochainD F k m c) = 0 := by
  funext μ
  rw [cochainD_apply]
  simp only [cochainD_apply, mul_sum]
  refine sum_sum_eq_zero (R := F) (k + 2)
    (fun j i => c ((μ.comp (face (k + 1) j)).comp (face k i))) ?_
  intro i j h
  exact congrArg c (congrArg μ.comp (face_comp_face k h))

variable (F) in
/-- **The cocycles of the standard simplices.** -/
abbrev cocycles (k : ℕ) : SimplicialModule F where
  obj m := LinearMap.ker (cochainD F k m)
  map f := ((cochains F k).map f).restrict fun c hc => by
    rw [LinearMap.mem_ker] at hc ⊢
    rw [cochainD_map, hc, map_zero]
  map_id _ := rfl
  map_comp _ _ _ := rfl

theorem cocycles_map_val {k m n : ℕ} (f : Cell m n) (c : (cocycles F k).obj n) :
    ((cocycles F k).map f c).1 = (cochains F k).map f c.1 :=
  rfl

/-- The cocycle condition. -/
theorem cocycles_sum {k m : ℕ} (c : (cocycles F k).obj m) (μ : Cell (k + 1) m) :
    ∑ j ∈ range (k + 2), (-1 : F) ^ j * c.1 (μ.comp (face k j)) = 0 :=
  congrFun (LinearMap.mem_ker.1 c.2) μ

/-- The coboundary of a cochain as a cocycle. -/
def coboundary (k m : ℕ) : (cochains F k).obj m →ₗ[F] (cocycles F (k + 1)).obj m :=
  (cochainD F k m).codRestrict _ fun c => LinearMap.mem_ker.2 (cochainD_cochainD c)

theorem coboundary_val {k m : ℕ} (c : (cochains F k).obj m) :
    (coboundary k m c).1 = cochainD F k m c :=
  rfl

theorem coboundary_map {k m n : ℕ} (f : Cell m n) (c : (cochains F k).obj n) :
    coboundary k m ((cochains F k).map f c) = (cocycles F (k + 1)).map f (coboundary k n c) :=
  rfl

/-- The cone of a cell on the vertex `0`. -/
def cone {k m : ℕ} (μ : Cell k m) : Cell (k + 1) m where
  toFun x := if h : x.1 = 0 then 0 else μ ⟨x.1 - 1, by omega⟩
  monotone' x y h := by
    have h' : x.1 ≤ y.1 := h
    dsimp only
    split_ifs with hx hy
    · exact le_rfl
    · exact Fin.zero_le _
    · omega
    · exact μ.monotone' (Fin.mk_le_mk.2 (by omega))

theorem cone_zero {k m : ℕ} (μ : Cell k m) : (cone μ).comp (face k 0) = μ := by
  refine cell_ext fun x => ?_
  have e : face k 0 x = ⟨x.1 + 1, by omega⟩ := Fin.ext (by simp [face_val])
  rw [cell_comp_val, e]
  rfl

theorem cone_succ {k m : ℕ} (μ : Cell (k + 1) m) (j : ℕ) :
    (cone μ).comp (face (k + 1) (j + 1)) = cone (μ.comp (face k j)) := by
  refine cell_ext fun x => ?_
  rw [cell_comp_val]
  by_cases hx : x.1 = 0
  · have e : face (k + 1) (j + 1) x = 0 := Fin.ext (by simp [face_val, hx])
    rw [e]
    change (0 : Fin (m + 1)).1 = (dite (x.1 = 0) _ _ : Fin (m + 1)).1
    rw [dite_eq_left hx]
  · have e : (face (k + 1) (j + 1) x).1 ≠ 0 := by
      rw [face_val]
      split_ifs <;> omega
    change (dite ((face (k + 1) (j + 1) x).1 = 0) _ _ : Fin (m + 1)).1 =
      (dite (x.1 = 0) _ _ : Fin (m + 1)).1
    rw [dite_eq_right hx, dite_eq_right e]
    refine congrArg (fun y => (μ y).1) (Fin.ext ?_)
    change (face (k + 1) (j + 1) x).1 - 1 = (face k j ⟨x.1 - 1, _⟩).1
    rw [face_val, face_val]
    dsimp only
    split_ifs <;> omega

/-- **The standard simplices are acyclic**: every cocycle of positive degree is a coboundary. -/
theorem coboundary_surjective (k m : ℕ) : Function.Surjective (coboundary (F := F) k m) := by
  intro c
  refine ⟨fun μ => c.1 (cone μ), Subtype.ext (funext fun μ => ?_)⟩
  have h := cocycles_sum c (cone μ)
  rw [sum_range_succ', pow_zero, one_mul, cone_zero] at h
  rw [coboundary_val, cochainD_apply, eq_comm, ← sub_eq_zero, sub_eq_add_neg, add_comm,
    ← sum_neg_distrib, ← h]
  refine congrArg (· + _) (sum_congr rfl fun j _ => ?_)
  rw [cone_succ, pow_succ]
  ring

end Hom

section Contraction

variable {F : Type} [CommRing F]

/-- **The prism on a cochain**: the pullback along the codegeneracy `i`, cut off to the cells with
first vertex beyond `i`. -/
def prism (k m i : ℕ) : (Cell k m → F) →ₗ[F] (Cell k (m + 1) → F) where
  toFun b μ := if i < (μ 0).1 then b ((degen m i).comp μ) else 0
  map_add' b b' := funext fun μ => by
    simp only [Pi.add_apply]
    split_ifs
    · rfl
    · rw [add_zero]
  map_smul' r b := funext fun μ => by
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs
    · rfl
    · rw [smul_zero]

/-- The cochain cut off to the cells with first vertex at least `i`. -/
def cutoff {k m : ℕ} (i : ℕ) (b : Cell k m → F) : Cell k m → F :=
  fun μ => if i ≤ (μ 0).1 then b μ else 0

theorem cutoff_zero {k m : ℕ} (b : Cell k m → F) : cutoff 0 b = b :=
  funext fun _ => ite_eq_left (Nat.zero_le _)

theorem cutoff_top {k m : ℕ} (b : Cell k m → F) : cutoff (m + 1) b = 0 :=
  funext fun μ => ite_eq_right (by have := (μ 0).2; omega)

theorem prism_apply {k m i : ℕ} (b : Cell k m → F) (μ : Cell k (m + 1)) :
    prism k m i b μ = if i < (μ 0).1 then b ((degen m i).comp μ) else 0 :=
  rfl

theorem map_prism_self {k m i : ℕ} (hi : i ≤ m) (b : Cell k m → F) :
    (cochains F k).map (face m i) (prism k m i b) = cutoff i b := by
  funext μ
  rw [cochains_map_apply, prism_apply, cutoff, ← OrderHom.comp_assoc, degen_comp_face_self m hi]
  refine if_congr ?_ rfl rfl
  rw [cell_comp_val, face_val]
  split_ifs <;> omega

theorem map_prism_succ {k m i : ℕ} (hi : i ≤ m) (b : Cell k m → F) :
    (cochains F k).map (face m (i + 1)) (prism k m i b) = cutoff (i + 1) b := by
  funext μ
  rw [cochains_map_apply, prism_apply, cutoff, ← OrderHom.comp_assoc, degen_comp_face_succ m hi]
  refine if_congr ?_ rfl rfl
  rw [cell_comp_val, face_val]
  split_ifs <;> omega

theorem map_prism_of_lt {k m i j : ℕ} (h : j ≤ i) (hi : i ≤ m) (b : Cell k (m + 1) → F) :
    (cochains F k).map (face (m + 1) j) (prism k (m + 1) (i + 1) b) =
      prism k m i ((cochains F k).map (face m j) b) := by
  funext μ
  rw [cochains_map_apply, prism_apply, prism_apply, cochains_map_apply, ← OrderHom.comp_assoc,
    ← OrderHom.comp_assoc, degen_comp_face_of_lt m h hi]
  refine if_congr ?_ rfl rfl
  rw [cell_comp_val, face_val]
  split_ifs <;> omega

theorem map_prism_of_gt {k m i j : ℕ} (h : i < j) (hj : j ≤ m + 1) (b : Cell k (m + 1) → F) :
    (cochains F k).map (face (m + 1) (j + 1)) (prism k (m + 1) i b) =
      prism k m i ((cochains F k).map (face m j) b) := by
  funext μ
  rw [cochains_map_apply, prism_apply, prism_apply, cochains_map_apply, ← OrderHom.comp_assoc,
    ← OrderHom.comp_assoc, degen_comp_face_of_gt m h hj]
  refine if_congr ?_ rfl rfl
  rw [cell_comp_val, face_val]
  split_ifs <;> omega

/-- **The operations on all cochains are acyclic**, in every degree. -/
theorem exactAt_hom_cochains (k : ℕ) (M : CosimplicialModule F) (m : ℕ) :
    (hom (cochains F k) M).ExactAt m := by
  intro (φ : (Cell k m → F) →ₗ[F] M.obj m) hφ
  have hφ' : ∀ b : Cell k (m + 1) → F, ∑ j ∈ range (m + 2),
      (-1 : F) ^ j • M.map (face m j) (φ ((cochains F k).map (face m j) b)) = 0 := fun b =>
    (hom_d_apply (V := cochains F k) φ b).symm.trans
      (congrArg (fun ψ : (Cell k (m + 1) → F) →ₗ[F] M.obj (m + 1) => ψ b) hφ)
  have hs : ∀ i ≤ m, ∀ j, (i = j ∨ i + 1 = j) → ∀ b : Cell k m → F, M.map (degen m i)
      (M.map (face m j) (φ ((cochains F k).map (face m j) (prism k m i b)))) =
        φ (cutoff j b) := by
    rintro i hi j (rfl | rfl) b
    · rw [← M.map_comp, degen_comp_face_self m hi, M.map_id, map_prism_self hi]
    · rw [← M.map_comp, degen_comp_face_succ m hi, M.map_id, map_prism_succ hi]
  cases m with
  | zero =>
    refine ((hom (cochains F k) M).mem_cob_zero).2 (LinearMap.ext fun b : Cell k 0 → F => ?_)
    have h := congrArg (M.map (degen 0 0)) (hφ' (prism k 0 0 b))
    rw [sum_range_succ, sum_range_one, map_add, map_smul, map_smul, hs 0 le_rfl 0 (Or.inl rfl),
      hs 0 le_rfl 1 (Or.inr rfl), cutoff_zero, cutoff_top, map_zero, map_zero, smul_zero, add_zero,
      pow_zero, one_smul] at h
    exact h
  | succ m =>
    refine ((hom (cochains F k) M).mem_cob_succ).2
      ⟨∑ i ∈ range (m + 1), (-1 : F) ^ i • (M.map (degen m i) ∘ₗ φ ∘ₗ prism k m i), ?_⟩
    refine LinearMap.ext fun b : Cell k (m + 1) → F => ?_
    have h := prism_sum (R := F) m
      (fun i j => M.map ((face m j).comp (degen m i))
        (φ (prism k m i ((cochains F k).map (face m j) b))))
      (fun i j => M.map (degen (m + 1) i)
        (M.map (face (m + 1) j) (φ ((cochains F k).map (face (m + 1) j) (prism k (m + 1) i b)))))
      (fun i => φ (cutoff i b))
      (fun i j h hi => by
        dsimp only
        rw [← M.map_comp, degen_comp_face_of_lt m h hi, map_prism_of_lt h hi])
      (fun i hi => hs i hi i (Or.inl rfl) b) (fun i hi => hs i hi _ (Or.inr rfl) b)
      (fun i j h hj => by
        dsimp only
        rw [← M.map_comp, degen_comp_face_of_gt m h hj, map_prism_of_gt h hj])
    have h₀ : ∑ i ∈ range (m + 2), ∑ j ∈ range (m + 3), (-1 : F) ^ i • (-1 : F) ^ j •
        M.map (degen (m + 1) i) (M.map (face (m + 1) j)
          (φ ((cochains F k).map (face (m + 1) j) (prism k (m + 1) i b)))) = 0 := by
      refine sum_eq_zero fun i _ => ?_
      rw [← smul_sum]
      have e := congrArg (M.map (degen (m + 1) i)) (hφ' (prism k (m + 1) i b))
      rw [map_sum, map_zero] at e
      rw [show ∑ j ∈ range (m + 3), (-1 : F) ^ j • M.map (degen (m + 1) i) (M.map (face (m + 1) j)
          (φ ((cochains F k).map (face (m + 1) j) (prism k (m + 1) i b)))) = 0 from
        (sum_congr rfl fun j _ => (map_smul _ _ _).symm).trans e, smul_zero]
    rw [h₀, zero_add, cutoff_zero, cutoff_top, map_zero, sub_zero] at h
    refine (hom_d_apply (V := cochains F k) _ b).trans (Eq.trans ?_ h)
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [LinearMap.sum_apply, map_sum, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, map_smul, smul_comm, M.map_comp]
    rfl

end Contraction

section Shift

variable {F : Type} [Field F]

/-- **The shift of degree**: a cocycle `φ` of operations on `(k + 1)`-cocycles gives a cocycle `ψ`
of operations on `k`-cocycles, and `φ` is a coboundary if `ψ` is one. More generally this holds for
the extensions `ψ` to all cochains with `δψ = φ ∘ δ`. -/
theorem mem_cob_of_restrict {k m : ℕ} (M : CosimplicialModule F)
    (φ : (cocycles F (k + 1)).obj (m + 1) →ₗ[F] M.obj (m + 1))
    (ψ : (cochains F k).obj m →ₗ[F] M.obj m)
    (h : (hom (cochains F k) M).d m ψ = φ ∘ₗ coboundary k (m + 1))
    (hψ : (ψ ∘ₗ (LinearMap.ker (cochainD F k m)).subtype : (hom (cocycles F k) M).obj m) ∈
      (hom (cocycles F k) M).cob m) :
    (φ : (hom (cocycles F (k + 1)) M).obj (m + 1)) ∈ (hom (cocycles F (k + 1)) M).cob (m + 1) := by
  -- a cochain operation `ψ'` with `δψ' = φ ∘ δ` that vanishes on cocycles
  obtain ⟨ψ', h', h₀⟩ : ∃ ψ' : (cochains F k).obj m →ₗ[F] M.obj m,
      (hom (cochains F k) M).d m ψ' = φ ∘ₗ coboundary k (m + 1) ∧
        ∀ c : (cocycles F k).obj m, ψ' c.1 = 0 := by
    cases m with
    | zero =>
      exact ⟨ψ, h, fun c => LinearMap.congr_fun ((CosimplicialModule.mem_cob_zero _).1 hψ) c⟩
    | succ m =>
      obtain ⟨χ, hχ⟩ := (CosimplicialModule.mem_cob_succ _).1 hψ
      obtain ⟨χ', hχ'⟩ := LinearMap.exists_extend (p := LinearMap.ker (cochainD F k m))
        (χ : (cocycles F k).obj m →ₗ[F] M.obj m)
      refine ⟨ψ - (hom (cochains F k) M).d m χ', ?_, fun c => ?_⟩
      · refine (map_sub ((hom (cochains F k) M).d (m + 1)) ψ _).trans ?_
        rw [CosimplicialModule.d_d]
        exact (sub_zero _).trans h
      · refine sub_eq_zero.2 (Eq.trans (LinearMap.congr_fun hχ c).symm ?_)
        refine (hom_d_apply (V := cocycles F k) χ c).trans
          (Eq.trans ?_ (hom_d_apply (V := cochains F k) χ' c.1).symm)
        exact sum_congr rfl fun j _ => congrArg (fun x => _ • M.map _ x)
          (LinearMap.congr_fun hχ' ((cocycles F k).map (face m j) c)).symm
  obtain ⟨κ, hκ⟩ := (coboundary (F := F) k m).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (coboundary_surjective k m))
  have hκ' : ∀ b : (cochains F k).obj m, ψ' (κ (coboundary k m b)) = ψ' b := fun b => by
    rw [← sub_eq_zero, ← map_sub]
    refine h₀ ⟨κ (coboundary k m b) - b, LinearMap.mem_ker.2 ?_⟩
    refine (map_sub (cochainD F k m) _ _).trans (sub_eq_zero.2 ?_)
    exact congrArg Subtype.val (LinearMap.congr_fun hκ (coboundary k m b))
  refine (CosimplicialModule.mem_cob_succ _).2 ⟨ψ' ∘ₗ κ, LinearMap.ext fun c => ?_⟩
  obtain ⟨b, rfl⟩ := coboundary_surjective k (m + 1) c
  refine (hom_d_apply (V := cocycles F (k + 1)) (ψ' ∘ₗ κ) _).trans
    (Eq.trans ?_ (LinearMap.congr_fun h' b))
  refine Eq.trans (sum_congr rfl fun j _ => ?_) (hom_d_apply (V := cochains F k) ψ' b).symm
  exact congrArg (fun x => _ • M.map _ x) (hκ' ((cochains F k).map (face m j) b))

/-- For every cocycle `φ` of operations on `(k + 1)`-cocycles there is `ψ` with `δψ = φ ∘ δ`, and
its restriction to the cocycles is a cocycle. -/
theorem exists_extension {k m : ℕ} (M : CosimplicialModule F)
    (φ : (cocycles F (k + 1)).obj (m + 1) →ₗ[F] M.obj (m + 1))
    (hφ : (hom (cocycles F (k + 1)) M).d (m + 1) φ = 0) :
    ∃ ψ : (cochains F k).obj m →ₗ[F] M.obj m,
      (hom (cochains F k) M).d m ψ = φ ∘ₗ coboundary k (m + 1) ∧
      (hom (cocycles F k) M).d m (ψ ∘ₗ (LinearMap.ker (cochainD F k m)).subtype) = 0 := by
  have h₁ : (hom (cochains F k) M).d (m + 1) (φ ∘ₗ coboundary k (m + 1)) = 0 := by
    refine LinearMap.ext fun b => ?_
    refine (hom_d_apply (V := cochains F k) (φ ∘ₗ coboundary k (m + 1)) b).trans ?_
    exact (hom_d_apply (V := cocycles F (k + 1)) φ (coboundary k (m + 2) b)).symm.trans
      (LinearMap.congr_fun hφ (coboundary k (m + 2) b))
  obtain ⟨ψ, hψ⟩ := (CosimplicialModule.mem_cob_succ _).1 (exactAt_hom_cochains k M (m + 1) _ h₁)
  refine ⟨ψ, hψ, LinearMap.ext fun c => ?_⟩
  refine (hom_d_apply (V := cocycles F k) _ c).trans
    ((hom_d_apply (V := cochains F k) ψ c.1).symm.trans ((LinearMap.congr_fun hψ c.1).trans ?_))
  change φ (coboundary k (m + 1) c.1) = 0
  rw [show coboundary k (m + 1) c.1 = 0 from Subtype.ext (LinearMap.mem_ker.1 c.2), map_zero]

theorem ExactAt.hom_cocycles_succ {k m : ℕ} {M : CosimplicialModule F}
    (h : (hom (cocycles F k) M).ExactAt m) : (hom (cocycles F (k + 1)) M).ExactAt (m + 1) :=
  fun φ hφ =>
    let ⟨ψ, h₁, h₂⟩ := exists_extension M φ hφ
    mem_cob_of_restrict M φ ψ h₁ (h _ h₂)

theorem exactAt_hom_cocycles_zero (k : ℕ) (M : CosimplicialModule F) :
    (hom (cocycles F (k + 1)) M).ExactAt 0 := by
  intro φ hφ
  have h₁ : (hom (cochains F k) M).d 0 (φ ∘ₗ coboundary k 0) = 0 := by
    refine LinearMap.ext fun b => ?_
    refine (hom_d_apply (V := cochains F k) (φ ∘ₗ coboundary k 0) b).trans ?_
    exact (hom_d_apply (V := cocycles F (k + 1)) φ (coboundary k 1 b)).symm.trans
      (LinearMap.congr_fun hφ (coboundary k 1 b))
  have h₂ := (CosimplicialModule.mem_cob_zero _).1 (exactAt_hom_cochains k M 0 _ h₁)
  refine (CosimplicialModule.mem_cob_zero _).2 (LinearMap.ext fun c => ?_)
  obtain ⟨b, rfl⟩ := coboundary_surjective k 0 c
  exact LinearMap.congr_fun h₂ b

theorem Concentrated.hom_cocycles_succ {k n : ℕ} {M : CosimplicialModule F}
    (h : (hom (cocycles F k) M).Concentrated n) :
    (hom (cocycles F (k + 1)) M).Concentrated (n + 1) where
  exactAt m hm := by
    cases m with
    | zero => exact exactAt_hom_cocycles_zero k M
    | succ m => exact ExactAt.hom_cocycles_succ (h.exactAt m fun e => hm (congrArg _ e))
  dependent φ φ' hφ hφ' := by
    obtain ⟨ψ, h₁, h₂⟩ := exists_extension M φ hφ
    obtain ⟨ψ', h₁', h₂'⟩ := exists_extension M φ' hφ'
    obtain ⟨a, b, hab, hc⟩ := h.dependent _ _ h₂ h₂'
    refine ⟨a, b, hab, mem_cob_of_restrict M _ (a • ψ + b • ψ') ?_ hc⟩
    refine (map_add ((hom (cochains F k) M).d n) (a • ψ) (b • ψ')).trans ?_
    refine (congrArg₂ (· + ·) (map_smul ((hom (cochains F k) M).d n) a ψ)
      (map_smul ((hom (cochains F k) M).d n) b ψ')).trans ?_
    rw [h₁, h₁']
    rfl

/-- The vertex `0` as a cell. -/
def vertex (m : ℕ) : Cell 0 m := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

/-- A cocycle of degree `0` is constant. -/
theorem cocycles_zero_const {m : ℕ} (c : (cocycles F 0).obj m) (μ : Cell 0 m) :
    c.1 μ = c.1 (vertex m) := by
  have h := cocycles_sum c (cone μ)
  rw [sum_range_succ, sum_range_one, pow_zero, one_mul, pow_one, neg_one_mul, cone_zero,
    ← sub_eq_add_neg, sub_eq_zero] at h
  rw [h]
  refine congrArg c.1 (cell_ext fun x => ?_)
  obtain rfl : x = 0 := Fin.ext (by have := x.2; change x.1 = 0; omega)
  rfl

/-- The constant cocycle. -/
def constCocycle (F : Type) [Field F] (m : ℕ) : (cocycles F 0).obj m :=
  ⟨fun _ => 1, LinearMap.mem_ker.2 (funext fun μ => by
    rw [cochainD_apply, sum_range_succ, sum_range_one, pow_zero, pow_one, mul_one, mul_one,
      add_neg_cancel]
    rfl)⟩

/-- The operations on cocycles of degree `0` are the module `M` itself. -/
theorem Concentrated.hom_cocycles_zero {n : ℕ} {M : CosimplicialModule F}
    (h : M.Concentrated n) : (hom (cocycles F 0) M).Concentrated n := by
  let φ : CosimplicialModule.Hom M (hom (cocycles F 0) M) :=
    { app := fun m =>
        { toFun := fun x => (LinearMap.toSpanSingleton F (M.obj m) x) ∘ₗ
            LinearMap.proj (vertex m) ∘ₗ (LinearMap.ker (cochainD F 0 m)).subtype
          map_add' := fun x y => LinearMap.ext fun c => smul_add _ _ _
          map_smul' := fun r x => LinearMap.ext fun c => smul_comm _ _ _ }
      naturality := fun {m n} f x => LinearMap.ext fun c => by
        change c.1 (vertex n) • M.map f x = M.map f (c.1 (f.comp (vertex m)) • x)
        rw [map_smul, cocycles_zero_const c (f.comp (vertex m))] }
  let ψ : CosimplicialModule.Hom (hom (cocycles F 0) M) M :=
    { app := fun m => LinearMap.applyₗ (constCocycle F m)
      naturality := fun f x => rfl }
  refine h.of_iso φ ψ fun m x => LinearMap.ext fun c => ?_
  change c.1 (vertex m) • (x : (cocycles F 0).obj m →ₗ[F] M.obj m) (constCocycle F m) =
    (x : (cocycles F 0).obj m →ₗ[F] M.obj m) c
  rw [← map_smul]
  refine congrArg _ (Subtype.ext (funext fun μ => ?_))
  rw [cocycles_zero_const c μ]
  exact mul_one _

/-- **The cohomology of the operations on `k`-cocycles**: if the cohomology of `M` is concentrated
in degree `n`, then the cohomology of `hom (cocycles F k) M` is concentrated in degree `k + n`. -/
theorem concentrated_hom_cocycles {n : ℕ} {M : CosimplicialModule F} (h : M.Concentrated n)
    (k : ℕ) : (hom (cocycles F k) M).Concentrated (k + n) := by
  induction k with
  | zero => rw [Nat.zero_add]; exact Concentrated.hom_cocycles_zero h
  | succ k ih => rw [Nat.succ_add]; exact Concentrated.hom_cocycles_succ ih

end Shift

end TopComb.ReducedPower
