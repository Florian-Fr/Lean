module

public import AdmissiblePrescribable.PLApprox.Interp

@[expose] public section

/-!
# PL interpolation is PL, continuous and approximating (PLApproxInput, step 3)

`interp m Y x = ∑_{b ∈ Lat} ψ b x • Y b` is the PL interpolation of the values `Y b ∈ ℝ^d` at the
lattice points `pt b` of the edgewise subdivision of `Δ_N`.

* `isPLOn_interp`: `interp m Y` is PL on `|K|` (`IsPLOn`): the pieces are the carriers
  `{pt b : ψ b x > 0}` of the points `x ∈ |K|`; these are affinely independent (a subset of the
  Kuhn vertices of `x`), their convex hulls lie in `|K|` (`pt_mem_face`: carriers of `x` lie in the
  closed face of `supp x`), and `interp m Y` is affine on the Kuhn simplex containing them.
* `continuous_interp`, `interp_pt` (vertex values).
* `exists_approx`: for `f` continuous on `|K|` and `ε > 0` there are `m > 0` and `δ > 0` such that
  `‖interp m Y - f‖ < ε` on `|K|` whenever `‖Y b - f (pt b)‖ < δ` for the lattice points in `|K|`.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

namespace PLApprox

variable {N : ℕ}

/-! ### Affine functions -/

/-- `F` agrees with an affine map. -/
def IsAff {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] (F : V → W) :
    Prop :=
  ∃ g : V →ᵃ[ℝ] W, ∀ y, F y = g y

section Aff

variable {V W U : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup U] [Module ℝ U]

theorem IsAff.const (c : W) : IsAff (fun _ : V => c) := ⟨AffineMap.const ℝ V c, fun _ => rfl⟩

theorem IsAff.linear (L : V →ₗ[ℝ] W) : IsAff L := ⟨L.toAffineMap, fun _ => rfl⟩

theorem IsAff.congr {F G : V → W} (hF : IsAff F) (h : ∀ y, F y = G y) : IsAff G := by
  obtain ⟨g, hg⟩ := hF
  exact ⟨g, fun y => (h y).symm.trans (hg y)⟩

theorem IsAff.add {F G : V → W} (hF : IsAff F) (hG : IsAff G) : IsAff fun y => F y + G y := by
  obtain ⟨f, hf⟩ := hF
  obtain ⟨g, hg⟩ := hG
  exact ⟨f + g, fun y => by beta_reduce; rw [hf, hg]; rfl⟩

theorem IsAff.sub {F G : V → W} (hF : IsAff F) (hG : IsAff G) : IsAff fun y => F y - G y := by
  obtain ⟨f, hf⟩ := hF
  obtain ⟨g, hg⟩ := hG
  exact ⟨f - g, fun y => by beta_reduce; rw [hf, hg]; rfl⟩

theorem IsAff.comp {F : W → U} {G : V → W} (hF : IsAff F) (hG : IsAff G) :
    IsAff fun y => F (G y) := by
  obtain ⟨f, hf⟩ := hF
  obtain ⟨g, hg⟩ := hG
  exact ⟨f.comp g, fun y => by beta_reduce; rw [hg, hf]; rfl⟩

theorem IsAff.smul_const {φ : V → ℝ} (hφ : IsAff φ) (w : W) : IsAff fun y => φ y • w := by
  obtain ⟨g, hg⟩ := hφ
  exact ⟨(LinearMap.id.smulRight w).toAffineMap.comp g, fun y => by simp [hg]⟩

theorem IsAff.sum {ι : Type*} (s : Finset ι) {F : ι → V → W} (h : ∀ j ∈ s, IsAff (F j)) :
    IsAff fun y => ∑ j ∈ s, F j y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsAff.const (V := V) (0 : W)
  | insert j s hj ih =>
    simp only [sum_insert hj]
    exact (h j (mem_insert_self _ _)).add (ih fun k hk => h k (mem_insert_of_mem hk))

end Aff

/-! ### The cumulative coordinates are linear -/

theorem xs_add (x y : Fin (N + 1) → ℝ) (k : ℕ) : xs (x + y) k = xs x k + xs y k := by
  unfold xs
  split_ifs <;> simp

theorem xs_smul (c : ℝ) (x : Fin (N + 1) → ℝ) (k : ℕ) : xs (c • x) k = c * xs x k := by
  unfold xs
  split_ifs <;> simp

/-- `u` as a linear map. -/
def ucL (m : ℕ) : (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun := uc m
  map_add' x y := by
    funext i
    simp only [uc, cs, xs_add, sum_add_distrib, Pi.add_apply]
    ring
  map_smul' c x := by
    funext i
    simp only [uc, cs, xs_smul, ← mul_sum, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem ucL_apply (m : ℕ) (x : Fin (N + 1) → ℝ) : ucL m x = uc m x := rfl

theorem uc_zero (m : ℕ) : uc m (0 : Fin (N + 1) → ℝ) = 0 := (ucL m).map_zero

theorem uc_sum_smul (m : ℕ) {ι : Type*} (s : Finset ι) (w : ι → ℝ) (p : ι → Fin (N + 1) → ℝ) :
    uc m (∑ j ∈ s, w j • p j) = ∑ j ∈ s, w j • uc m (p j) := by
  rw [← ucL_apply, map_sum]
  simp only [map_smul, ucL_apply]

/-! ### Kuhn simplices -/

theorem isAff_tt (π : Equiv.Perm (Fin N)) (k : ℕ) :
    IsAff fun t : Fin N → ℝ => Kuhn.tt π t k := by
  cases k with
  | zero => exact (IsAff.const (1 : ℝ)).congr fun t => (Kuhn.tt_zero (π := π) (t := t)).symm
  | succ k =>
    by_cases h : k < N
    · refine (IsAff.linear (LinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) (π ⟨k, h⟩))).congr
        fun t => ?_
      simp [Kuhn.tt, h]
    · refine (IsAff.const (V := Fin N → ℝ) (0 : ℝ)).congr fun t => ?_
      simp [Kuhn.tt, h]

theorem isAff_μ (π : Equiv.Perm (Fin N)) (j : ℕ) : IsAff fun t : Fin N → ℝ => Kuhn.μ π t j :=
  (isAff_tt π j).sub (isAff_tt π (j + 1))

/-- The closed Kuhn simplex with base `a` and order `π`. -/
def KS (m : ℕ) (a : Fin N → ℤ) (π : Equiv.Perm (Fin N)) : Set (Fin (N + 1) → ℝ) :=
  {y | Kuhn.Ordered π (uc m y - fun i => (a i : ℝ))}

theorem convex_KS (m : ℕ) (a : Fin N → ℤ) (π : Equiv.Perm (Fin N)) : Convex ℝ (KS m a π) := by
  intro y hy z hz s t hs ht hst
  have hy' : Kuhn.Ordered π (uc m y - fun i => (a i : ℝ)) := hy
  have hz' : Kuhn.Ordered π (uc m z - fun i => (a i : ℝ)) := hz
  have e : uc m (s • y + t • z) - (fun i => (a i : ℝ)) =
      s • (uc m y - fun i => (a i : ℝ)) + t • (uc m z - fun i => (a i : ℝ)) := by
    rw [← ucL_apply, map_add, map_smul, map_smul, ucL_apply, ucL_apply]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination (a i : ℝ) * hst
  show Kuhn.Ordered π _
  rw [e]
  obtain ⟨hy1, hy2⟩ := hy'
  obtain ⟨hz1, hz2⟩ := hz'
  refine ⟨fun i => ⟨?_, ?_⟩, fun l l' hll' => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [(hy1 i).1, (hz1 i).1]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [(hy1 i).2, (hz1 i).2]
  · have h1 := hy2 hll'
    have h2 := hz2 hll'
    simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    nlinarith

theorem ordered_pre (π : Equiv.Perm (Fin N)) (j : ℕ) :
    Kuhn.Ordered π (fun i => (Kuhn.pre π j i : ℝ)) := by
  refine ⟨fun i => ?_, fun l l' hll' => ?_⟩
  · simp only [Kuhn.pre]
    split_ifs <;> norm_num
  · show (Kuhn.pre π j (π l') : ℝ) ≤ Kuhn.pre π j (π l)
    simp only [Kuhn.pre, Equiv.symm_apply_apply]
    have := Fin.le_iff_val_le_val.1 hll'
    split_ifs <;> first | omega | norm_num

theorem pt_kv_mem_KS {m : ℕ} (hm : 0 < m) (x : Fin (N + 1) → ℝ) (j : ℕ) :
    pt m (kv m x j) ∈ KS m (kfl m x) (kperm m x) := by
  show Kuhn.Ordered _ _
  rw [uc_pt hm]
  convert ordered_pre (kperm m x) j using 1
  funext i
  simp [kv]

/-- **`interp` is affine on Kuhn simplices.** -/
theorem exists_affine_interp_KS {d : ℕ} (m : ℕ) (Y : (Fin N → ℤ) → Fin d → ℝ) (a : Fin N → ℤ)
    (π : Equiv.Perm (Fin N)) :
    ∃ g : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ), ∀ y ∈ KS m a π,
      ∑ b ∈ Lat N m, ψ m b y • Y b = g y := by
  classical
  have hF : IsAff fun y => ∑ j ∈ range (N + 1), if a + Kuhn.pre π j ∈ Lat N m then
      Kuhn.μ π (uc m y - fun i => (a i : ℝ)) j • Y (a + Kuhn.pre π j) else 0 := by
    refine IsAff.sum _ fun j _ => ?_
    by_cases hc : a + Kuhn.pre π j ∈ Lat N m
    · simp only [hc, ↓reduceIte]
      exact ((isAff_μ π j).comp ((IsAff.linear (ucL m)).sub (IsAff.const _))).smul_const _
    · simp only [hc, ↓reduceIte]
      exact IsAff.const 0
  obtain ⟨g, hg⟩ := hF
  refine ⟨g, fun y hy => ?_⟩
  have hy' : Kuhn.Ordered π (uc m y - fun i => (a i : ℝ)) := hy
  rw [← hg]
  simp only [ψ_eq_of_ordered m hy', sum_smul, ite_smul, zero_smul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_ite_eq' (Lat N m) (a + Kuhn.pre π j) _

/-! ### Carriers -/

theorem exists_kv_of_ψ_pos {m : ℕ} {b : Fin N → ℤ} {x : Fin (N + 1) → ℝ} (h : 0 < ψ m b x) :
    ∃ j ≤ N, b = kv m x j ∧ 0 < kμ m x j := by
  rw [ψ_eq] at h
  obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  by_cases hb : b = kv m x j
  · rw [ite_eq_left hb] at hne
    exact ⟨j, by simp at hj; omega, hb, (Kuhn.μ_nonneg (kfr_ordered m x) j).lt_of_ne' hne⟩
  · rw [ite_eq_right hb] at hne
    exact absurd rfl hne

/-- The lattice points of positive weight at `x`. -/
def carrierL (m : ℕ) (x : Fin (N + 1) → ℝ) : Finset (Fin N → ℤ) :=
  (Lat N m).filter fun b => 0 < ψ m b x

/-- The carrier of `x`: the points `pt b` of positive weight. -/
def carrier (m : ℕ) (x : Fin (N + 1) → ℝ) : Finset (Fin (N + 1) → ℝ) :=
  (carrierL m x).image (pt m)

theorem affineIndependent_kv {m : ℕ} (hm : 0 < m) (x : Fin (N + 1) → ℝ) :
    AffineIndependent ℝ fun j : Fin (N + 1) => pt m (kv m x j) := by
  rw [affineIndependent_iff]
  intro s w hw0 hw1
  have hc : ∀ i, ∑ j ∈ s, w j * (Kuhn.pre (kperm m x) j i : ℝ) = 0 := by
    intro i
    have e1 : ∑ j ∈ s, w j * ((kfl m x i : ℝ) + (Kuhn.pre (kperm m x) j i : ℝ)) = 0 := by
      have := congrFun (congrArg (uc m) hw1) i
      rw [uc_sum_smul, uc_zero] at this
      simpa [uc_pt hm, kv] using this
    simpa only [mul_add, sum_add_distrib, ← sum_mul, hw0, zero_mul, zero_add] using e1
  have htail : ∀ k ≤ N, ∑ j ∈ s.filter (fun j : Fin (N + 1) => k ≤ (j : ℕ)), w j = 0 := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simpa using hw0
    · obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
      rw [sum_filter]
      refine (sum_congr rfl fun j _ => ?_).trans (hc (kperm m x ⟨l, by omega⟩))
      simp only [Kuhn.pre, Equiv.symm_apply_apply, Fin.val_mk]
      split_ifs <;> first | omega | simp
  intro e he
  have h1 : ∑ j ∈ s.filter (fun j : Fin (N + 1) => (e : ℕ) ≤ j), w j =
      w e + ∑ j ∈ s.filter (fun j : Fin (N + 1) => (e : ℕ) + 1 ≤ j), w j := by
    rw [← add_sum_erase (s.filter fun j : Fin (N + 1) => (e : ℕ) ≤ j) w
      (mem_filter.2 ⟨he, le_rfl⟩)]
    congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [mem_erase, mem_filter, ne_eq, Fin.ext_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2, by omega⟩
    · rintro ⟨h2, h3⟩
      exact ⟨by omega, h2, by omega⟩
  have h2 : ∑ j ∈ s.filter (fun j : Fin (N + 1) => (e : ℕ) + 1 ≤ j), w j = 0 := by
    rcases Nat.lt_or_ge (e : ℕ) N with h | h
    · exact htail _ h
    · refine sum_eq_zero fun j hj => absurd (mem_filter.1 hj).2 ?_
      have := j.2
      omega
  have := htail e (by have := e.2; omega)
  linarith

theorem carrier_subset_range {m : ℕ} (x : Fin (N + 1) → ℝ) :
    (↑(carrier m x) : Set (Fin (N + 1) → ℝ)) ⊆
      Set.range fun j : Fin (N + 1) => pt m (kv m x j) := by
  intro p hp
  rw [mem_coe] at hp
  simp only [carrier, carrierL, mem_image, mem_filter] at hp
  obtain ⟨b, ⟨_, hb⟩, rfl⟩ := hp
  obtain ⟨j, hj, rfl, _⟩ := exists_kv_of_ψ_pos hb
  exact ⟨⟨j, by omega⟩, rfl⟩

theorem affineIndependent_carrier {m : ℕ} (hm : 0 < m) (x : Fin (N + 1) → ℝ) :
    AffineIndependent ℝ ((↑) : carrier m x → Fin (N + 1) → ℝ) :=
  (affineIndependent_kv hm x).range.mono (carrier_subset_range x)

theorem carrier_subset_KS {m : ℕ} (hm : 0 < m) (x : Fin (N + 1) → ℝ) :
    (↑(carrier m x) : Set (Fin (N + 1) → ℝ)) ⊆ KS m (kfl m x) (kperm m x) := by
  intro p hp
  obtain ⟨j, rfl⟩ := carrier_subset_range x hp
  exact pt_kv_mem_KS hm x j

/-! ### Carriers lie in the face of the support -/

theorem Kuhn.pre_eq_ite {n : ℕ} {π : Equiv.Perm (Fin n)} {t : Fin n → ℝ} (h : Kuhn.Ordered π t)
    {j : ℕ} (hμ : 0 < Kuhn.μ π t j) (i : Fin n) :
    (Kuhn.pre π j i : ℝ) = if Kuhn.tt π t (j + 1) < t i then 1 else 0 := by
  have hpos : Kuhn.tt π t (j + 1) < Kuhn.tt π t j := by
    have : 0 < Kuhn.tt π t j - Kuhn.tt π t (j + 1) := hμ
    linarith
  rw [← Kuhn.tt_succ_symm (π := π) (t := t) i]
  simp only [Kuhn.pre]
  split_ifs with hl h2 h2
  · simp
  · exact absurd (hpos.trans_le (Kuhn.tt_antitone h (by omega))) h2
  · exact absurd h2 (not_lt.2 (Kuhn.tt_antitone h (by omega)))
  · simp

/-- The rounding rule of a Kuhn vertex. -/
def rnd (c s : ℝ) : ℝ := ⌊s⌋ + if c < Int.fract s then 1 else 0

theorem bb_kv {m : ℕ} {x : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N) {j : ℕ} (hμ : 0 < kμ m x j)
    {k : ℕ} (hk : k ≤ N + 1) :
    bb m (fun i => (kv m x j i : ℝ)) k =
      rnd (Kuhn.tt (kperm m x) (kfr m x) (j + 1)) (m * cs x k) := by
  have hc0 : 0 ≤ Kuhn.tt (kperm m x) (kfr m x) (j + 1) := Kuhn.tt_nonneg (kfr_ordered m x) _
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp [bb_zero, cs, rnd, not_lt.2 hc0]
  rcases Nat.lt_or_ge N k with hNk | hNk
  · rw [bb_of_lt _ _ hNk, show k = N + 1 by omega, cs_full, hx.2, mul_one]
    simp [rnd, not_lt.2 hc0]
  · obtain ⟨i, rfl⟩ : ∃ i : Fin N, k = (i : ℕ) + 1 := ⟨⟨k - 1, by omega⟩, by simp; omega⟩
    rw [bb_succ]
    simp only [kv, Pi.add_apply, Int.cast_add]
    rw [Kuhn.pre_eq_ite (kfr_ordered m x) hμ i]
    rfl

theorem pt_eq_zero_of_ψ_pos {m : ℕ} {b : Fin N → ℤ} {x : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N)
    (h : 0 < ψ m b x) {v : Fin (N + 1)} (hv : x v = 0) : pt m b v = 0 := by
  obtain ⟨j, hj, rfl, hμ⟩ := exists_kv_of_ψ_pos h
  simp only [pt, ptR]
  rw [bb_kv hx hμ (by omega), bb_kv hx hμ (by omega), cs_succ, xs_fin, hv, add_zero, sub_self,
    zero_div]

theorem convex_face (σ : Finset (Fin (N + 1))) : Convex ℝ (face σ) := by
  intro y hy z hz s t hs ht hst
  refine ⟨⟨fun v => ?_, ?_⟩, fun v hv => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hs (hy.1.1 v)) (mul_nonneg ht (hz.1.1 v))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hy.1.2,
      hz.1.2, mul_one, hst]
  · rw [mem_supp] at hv
    by_contra hvσ
    have hy0 : y v = 0 := by
      by_contra h'
      exact hvσ (hy.2 (mem_supp.2 h'))
    have hz0 : z v = 0 := by
      by_contra h'
      exact hvσ (hz.2 (mem_supp.2 h'))
    exact hv (by simp [hy0, hz0])

theorem face_subset_space' (K : Cx N) {σ : Finset (Fin (N + 1))} (hσ : σ ∈ K.faces) :
    face σ ⊆ K.space := fun _ hx =>
  ⟨hx.1.1, hx.1.2, K.down_closed σ hσ _ hx.2 (supp_nonempty_of_mem_Simplex hx.1)⟩

theorem pt_mem_face {m : ℕ} (hm : 0 < m) {b : Fin N → ℤ} {x : Fin (N + 1) → ℝ}
    (hx : x ∈ Simplex N) (hb : b ∈ Lat N m) (h : 0 < ψ m b x) : pt m b ∈ face (supp x) :=
  ⟨pt_mem_Simplex hm hb, fun v hv => by
    rw [mem_supp] at hv ⊢
    exact fun h0 => hv (pt_eq_zero_of_ψ_pos hx h h0)⟩

theorem pt_mem_space {m : ℕ} (hm : 0 < m) {K : Cx N} {b : Fin N → ℤ} {x : Fin (N + 1) → ℝ}
    (hx : x ∈ K.space) (hb : b ∈ Lat N m) (h : 0 < ψ m b x) : pt m b ∈ K.space :=
  face_subset_space' K hx.2.2 (pt_mem_face hm ⟨hx.1, hx.2.1⟩ hb h)

theorem convexHull_carrier_subset {m : ℕ} (hm : 0 < m) {K : Cx N} {x : Fin (N + 1) → ℝ}
    (hx : x ∈ K.space) : convexHull ℝ (↑(carrier m x) : Set (Fin (N + 1) → ℝ)) ⊆ K.space := by
  refine (convexHull_min (fun p hp => ?_) (convex_face _)).trans (face_subset_space' K hx.2.2)
  rw [mem_coe] at hp
  simp only [carrier, carrierL, mem_image, mem_filter] at hp
  obtain ⟨b, ⟨hb, hψ⟩, rfl⟩ := hp
  exact pt_mem_face hm ⟨hx.1, hx.2.1⟩ hb hψ

theorem sum_carrierL {M : Type*} [AddCommGroup M] [Module ℝ M] (m : ℕ) (x : Fin (N + 1) → ℝ)
    (F : (Fin N → ℤ) → M) :
    ∑ b ∈ carrierL m x, ψ m b x • F b = ∑ b ∈ Lat N m, ψ m b x • F b := by
  refine sum_filter_of_ne fun b _ hne => ?_
  refine (ψ_nonneg m b x).lt_of_ne' fun h0 => hne ?_
  rw [h0, zero_smul]

theorem mem_convexHull_carrier {m : ℕ} (hm : 0 < m) {x : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N) :
    x ∈ convexHull ℝ (↑(carrier m x) : Set (Fin (N + 1) → ℝ)) := by
  have h1 : ∑ b ∈ carrierL m x, ψ m b x = 1 := by
    have := sum_carrierL m x fun _ => (1 : ℝ)
    simp only [smul_eq_mul, mul_one] at this
    rw [this, sum_ψ hx]
  have h2 := sum_carrierL m x (pt m)
  rw [sum_ψ_smul_pt hm hx] at h2
  have hmem : ∑ b ∈ carrierL m x, ψ m b x • pt m b ∈
      convexHull ℝ (↑(carrier m x) : Set (Fin (N + 1) → ℝ)) :=
    (convex_convexHull ℝ _).sum_mem (fun b _ => ψ_nonneg m b x) h1 fun b hb =>
      subset_convexHull ℝ _ (mem_coe.2 (mem_image_of_mem _ hb))
  rwa [h2] at hmem

/-! ### The interpolation -/

/-- The PL interpolation of the values `Y` at the lattice points. -/
def interp {d : ℕ} (m : ℕ) (Y : (Fin N → ℤ) → Fin d → ℝ) (x : Fin (N + 1) → ℝ) : Fin d → ℝ :=
  ∑ b ∈ Lat N m, ψ m b x • Y b

theorem continuous_interp {d : ℕ} (m : ℕ) (Y : (Fin N → ℤ) → Fin d → ℝ) :
    Continuous (interp m Y) :=
  continuous_finsetSum _ fun b _ => (continuous_ψ m b).smul continuous_const

/-- **`interp` is PL on `|K|`.** -/
theorem isPLOn_interp {d m : ℕ} (hm : 0 < m) (K : Cx N) (Y : (Fin N → ℤ) → Fin d → ℝ) :
    IsPLOn K (interp m Y) := by
  classical
  let T : Finset (Finset (Fin (N + 1) → ℝ)) :=
    ((Lat N m).powerset.filter fun S => ∃ x ∈ K.space, S = carrierL m x).image
      fun S => S.image (pt m)
  have hT : ∀ P ∈ T, ∃ x ∈ K.space, P = carrier m x := by
    intro P hP
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hP
    obtain ⟨_, x, hx, rfl⟩ := mem_filter.1 hS
    exact ⟨x, hx, rfl⟩
  have hT' : ∀ x ∈ K.space, carrier m x ∈ T := fun x hx =>
    mem_image.2 ⟨carrierL m x, mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), x, hx, rfl⟩, rfl⟩
  refine ⟨T, fun P hP => ?_, ?_, fun P hP => ?_⟩
  · obtain ⟨x, -, rfl⟩ := hT P hP
    exact affineIndependent_carrier hm x
  · refine Set.Subset.antisymm (Set.iUnion₂_subset fun P hP => ?_) fun x hx => ?_
    · obtain ⟨x, hx, rfl⟩ := hT P hP
      exact convexHull_carrier_subset hm hx
    · exact Set.mem_iUnion₂.2 ⟨carrier m x, hT' x hx, mem_convexHull_carrier hm ⟨hx.1, hx.2.1⟩⟩
  · obtain ⟨x, -, rfl⟩ := hT P hP
    obtain ⟨g, hg⟩ := exists_affine_interp_KS m Y (kfl m x) (kperm m x)
    exact ⟨g, fun y hy => hg y (convexHull_min (carrier_subset_KS hm x) (convex_KS _ _ _) hy)⟩

/-! ### Approximation -/

theorem isCompact_space (K : Cx N) : IsCompact K.space := by
  have hS : IsCompact (Simplex N) :=
    (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
      (isClosed_Simplex N) fun _ hx v _ => ⟨hx.1 v, Simplex_le_one hx v⟩
  have hface : ∀ σ : Finset (Fin (N + 1)), IsCompact (face σ) := by
    intro σ
    have h : face σ = Simplex N ∩ ⋂ v, ⋂ (_ : v ∉ σ), {x : Fin (N + 1) → ℝ | x v = 0} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨hx, hs⟩
        exact ⟨hx, fun v hv => notMem_supp.1 fun h => hv (hs h)⟩
      · rintro ⟨hx, h0⟩
        exact ⟨hx, fun v hv => Classical.byContradiction fun h => mem_supp.1 hv (h0 v h)⟩
    rw [h]
    exact hS.inter_right (isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply v) continuous_const)
  have e : K.space = ⋃ σ ∈ K.faces, face σ := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · intro hx
      exact ⟨supp x, hx.2.2, ⟨⟨hx.1, hx.2.1⟩, subset_rfl⟩⟩
    · rintro ⟨σ, hσ, hx⟩
      exact face_subset_space' K hσ hx
  rw [e]
  exact (Set.toFinite K.faces).isCompact_biUnion fun σ _ => hface σ

/-- **Approximation.** For `f` continuous on `|K|` and `ε > 0`, there are `m > 0` and `δ > 0`
such that `interp m Y` is `ε`-close to `f` on `|K|` whenever `Y b` is `δ`-close to `f (pt b)` at
the lattice points in `|K|`. -/
theorem exists_approx {d : ℕ} (K : Cx N) {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f K.space) {ε : ℝ} (hε : 0 < ε) :
    ∃ m > 0, ∃ δ > 0, ∀ Y : (Fin N → ℤ) → Fin d → ℝ,
      (∀ b ∈ Lat N m, pt m b ∈ K.space → ‖Y b - f (pt m b)‖ < δ) →
      ∀ x ∈ K.space, ‖interp m Y x - f x‖ < ε := by
  obtain ⟨η, hη, hU⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_space K).uniformContinuousOn_of_continuous hf) (ε / 2) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / η)
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m := lt_trans (by positivity) hm
    exact_mod_cast this
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have h2m : 2 / (m : ℝ) < η := by
    rw [div_lt_iff₀ hm']
    rw [div_lt_iff₀ hη] at hm
    linarith
  refine ⟨m, hm0, ε / 2, by positivity, fun Y hY x hx => ?_⟩
  have hxS : x ∈ Simplex N := ⟨hx.1, hx.2.1⟩
  have hsum : ∑ b ∈ carrierL m x, ψ m b x = 1 := by
    have := sum_carrierL m x fun _ => (1 : ℝ)
    simp only [smul_eq_mul, mul_one] at this
    rw [this, sum_ψ hxS]
  have e : interp m Y x - f x = ∑ b ∈ carrierL m x, ψ m b x • (Y b - f x) := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, hsum, one_smul, interp, sum_carrierL]
  have hne : (carrierL m x).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h, sum_empty] at hsum
    exact zero_ne_one hsum
  rw [e]
  calc ‖∑ b ∈ carrierL m x, ψ m b x • (Y b - f x)‖
      ≤ ∑ b ∈ carrierL m x, ‖ψ m b x • (Y b - f x)‖ := norm_sum_le _ _
    _ < ∑ b ∈ carrierL m x, ψ m b x * ε := by
        refine sum_lt_sum_of_nonempty hne fun b hb => ?_
        obtain ⟨hbL, hψ⟩ := mem_filter.1 hb
        rw [norm_smul, Real.norm_of_nonneg (ψ_nonneg m b x)]
        refine mul_lt_mul_of_pos_left ?_ hψ
        have hpt := pt_mem_space hm0 hx hbL hψ
        have hd : dist x (pt m b) < η := by
          refine (dist_pi_lt_iff hη).2 fun v => ?_
          rw [Real.dist_eq]
          exact (abs_sub_pt_lt hm0 hx.2.1 hψ v).trans h2m
        have h1 := hU x hx (pt m b) hpt hd
        rw [dist_eq_norm] at h1
        calc ‖Y b - f x‖ = ‖(Y b - f (pt m b)) + (f (pt m b) - f x)‖ := by congr 1; abel
          _ ≤ ‖Y b - f (pt m b)‖ + ‖f (pt m b) - f x‖ := norm_add_le _ _
          _ < ε / 2 + ε / 2 := by
              refine add_lt_add (hY b hbL hpt) ?_
              rw [norm_sub_rev]
              exact h1
          _ = ε := by ring
    _ = ε := by rw [← sum_mul, hsum, one_mul]

end PLApprox

end AdmissiblePrescribable

end
