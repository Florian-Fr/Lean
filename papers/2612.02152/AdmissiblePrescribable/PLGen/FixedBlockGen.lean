module

public import AdmissiblePrescribable.PLGen.Pieces

@[expose] public section

/-!
# Blocks of fixed carriers, general form ((GP-fix) of `RelCore/Deduction.lean`, for C4′)

`fixed_block_bound_gen`: let `t b` (`b : Fin m`, `m ≥ 2`) be simplices of a complex, each inside
a cell `C (kb b)`, with open simplices in a set `R`, and affine maps `G b` such that equal values
of the `G b` at points of the open simplices force equal values of `h`. Simplices may repeat, and
the `G b` may be degenerate, but a repeated simplex carries a degenerate map. If the open cones
of the lifted vertex values `(G b v, 1)` share a point, then `GPOn C n h R` gives
`dim ⋂_b span (G b (t b), 1) + ∑_b φ b + m · d ≤ ∑_b n (kb b) + 1 + d`, where
`φ b = #t b - dim span (G b (t b), 1)` is the fibre dimension.

Proof. The coefficient tuples with a common value form `solSp`, of dimension at least
`dim ⋂ span + ∑ φ b` (the common value ranges over the intersection, the fibres are the kernels).
Normalize the common point to last coordinate `1`; nearby coefficient tuples with sums `1` are
positive and give tuples of points with a common image under `h`. Off finitely many proper affine
subspaces (where two points on a repeated simplex coincide; proper, since a degenerate carrier
can move alone along its fibre) the points are distinct, so the tuple lies in the multiple-point
set, and `finrank_le_of_dimLE_gen` applies.
-/

noncomputable section

open Set Finset Module Geometry

namespace AdmissiblePrescribable.PLGen

open PLApprox (liftw)

/-- A generic point avoids the zeros of an affine map that does not vanish identically. -/
theorem eventually_ne_zero_of_affine {Q V : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [AddCommGroup V] [Module ℝ V] (D : Q →ᵃ[ℝ] V) (hD : ∃ u, D u ≠ 0) :
    ∀ᶠ u in genericFilter Q, D u ≠ 0 := by
  by_cases hz : ∃ u₀, D u₀ = 0
  · obtain ⟨u₀, hu₀⟩ := hz
    obtain ⟨u₁, hu₁⟩ := hD
    have hlin : ∀ u, D.linear (u -ᵥ u₀) = D u := fun u => by
      rw [AffineMap.linear_apply_vsub, hu₀, vsub_eq_sub, sub_zero]
    have hker : (AffineSubspace.mk' u₀ (LinearMap.ker D.linear)).direction ≠ ⊤ := by
      rw [AffineSubspace.direction_mk']
      intro htop
      apply hu₁
      rw [← hlin]
      exact LinearMap.mem_ker.1 (htop ▸ Submodule.mem_top)
    filter_upwards [eventually_genericFilter_not_mem _ hker] with u hu hDu
    apply hu
    rw [AffineSubspace.mem_mk', LinearMap.mem_ker, hlin, hDu]
  · push Not at hz
    exact Filter.Eventually.of_forall hz

/-- **Lower bound**, generic form: an injective affine map sends the generic points of a nonempty
open set into a set of dimension `≤ k`. -/
theorem finrank_le_of_dimLE_gen {Q V : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [FiniteDimensional ℝ Q] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (f : Q →ᵃ[ℝ] V) (hf : Function.Injective f) {O : Set Q} (hO : IsOpen O) (hne : O.Nonempty)
    {P : Q → Prop} (hP : ∀ᶠ u in genericFilter Q, P u) {S : Set V}
    (hOS : ∀ u ∈ O, P u → f u ∈ S) {k : ℤ} (hS : DimLE S k) : (finrank ℝ Q : ℤ) ≤ k := by
  by_contra hlt
  push Not at hlt
  have hpre := hS.preimage_affine f hf
  obtain ⟨a, haO, haP, haS⟩ := genericFilter.exists_mem hO hne
    (hP.and (hpre.eventually_genericFilter_not_mem hlt))
  exact haS (hOS a haO haP)

variable {M d : ℕ}

local notation "𝔼" => Fin M → ℝ

/-- **Blocks of fixed carriers**, general form. -/
theorem fixed_block_bound_gen {ι : Type*} {C : ι → Set 𝔼} {n : ι → ℕ} {R : Set 𝔼}
    {h : 𝔼 → Fin d → ℝ} (hgp : GPOn C n h R) {K : SimplicialComplex ℝ 𝔼} {m : ℕ}
    (t : Fin m → Finset 𝔼) (ht : ∀ b, t b ∈ K.faces) (kb : Fin m → ι)
    (htC : ∀ b, convexHull ℝ (t b : Set 𝔼) ⊆ C (kb b)) (htR : ∀ b, openS (t b) ⊆ R)
    (G : Fin m → 𝔼 →ᵃ[ℝ] (Fin d → ℝ))
    (hG : ∀ b b' z z', z ∈ openS (t b) → z' ∈ openS (t b') → G b z = G b' z' → h z = h z')
    (hsep : ∀ b b', b ≠ b' → t b = t b' →
      ¬ LinearIndependent ℝ fun v : ↥(t b) => liftw (G b v) 1)
    (h2 : 2 ≤ m) {w : Fin (d + 1) → ℝ}
    (hw : ∀ b, w ∈ RelCore.openCone (fun v => liftw (G b v) 1) (t b)) :
    finrank ℝ ↥(⨅ b, Submodule.span ℝ ((fun v => liftw (G b v) 1) '' (t b : Set 𝔼))) +
      ∑ b, (#(t b) - finrank ℝ ↥(Submodule.span ℝ ((fun v => liftw (G b v) 1) '' (t b : Set 𝔼))))
      + m * d ≤ ∑ b, n (kb b) + 1 + d := by
  classical
  set X : Fin m → 𝔼 → Fin (d + 1) → ℝ := fun b v => liftw (G b v) 1 with hX
  set b₀ : Fin m := ⟨0, by omega⟩
  set Sol := solSp t X b₀ with hSol
  set W := ⨅ b, Submodule.span ℝ (X b '' (t b : Set 𝔼)) with hW
  set r : Fin m → ℕ := fun b => finrank ℝ ↥(Submodule.span ℝ (X b '' (t b : Set 𝔼))) with hr
  -- the last coordinate of a value is the sum of the coefficients
  have hlast : ∀ (q : CoefSp t) b, valL t X b q (Fin.last d) = ∑ v, q b v := fun q b => by
    simp only [valL, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, hX,
      smul_eq_mul, liftw_last, mul_one]
  -- the coefficient maps of the carriers
  let Lb : ∀ b, (↥(t b) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) := fun b =>
    Fintype.linearCombination ℝ fun v : ↥(t b) => X b v
  have hLb : ∀ b c, Lb b c = ∑ v, c v • X b v := fun b c => Fintype.linearCombination_apply _ _ _
  have hvalL : ∀ (q : CoefSp t) b, valL t X b q = Lb b (q b) := fun q b => by
    rw [hLb]; rfl
  have hrange : ∀ b, LinearMap.range (Lb b) = Submodule.span ℝ (X b '' (t b : Set 𝔼)) := fun b => by
    rw [Fintype.range_linearCombination]
    congr 1; ext x; simp
  have hker : ∀ b, finrank ℝ ↥(LinearMap.ker (Lb b)) = #(t b) - r b := fun b => by
    have := LinearMap.finrank_range_add_finrank_ker (Lb b)
    rw [hrange, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
    simp only [hr]
    omega
  -- `dim Sol ≥ dim W + ∑ φ`
  let π : ↥Sol →ₗ[ℝ] (Fin (d + 1) → ℝ) := valL t X b₀ ∘ₗ Sol.subtype
  have hπW : W ≤ LinearMap.range π := by
    intro x hx
    have hxb : ∀ b, ∃ c, Lb b c = x := fun b => by
      have : x ∈ LinearMap.range (Lb b) := by
        rw [hrange]; exact (Submodule.mem_iInf _).1 hx b
      exact this
    choose c hc using hxb
    refine ⟨⟨c, mem_solSp.2 fun b => ?_⟩, ?_⟩
    · rw [hvalL, hvalL, hc, hc]
    · show valL t X b₀ c = x
      rw [hvalL, hc]
  let E : ((b : Fin m) → ↥(LinearMap.ker (Lb b))) →ₗ[ℝ] CoefSp t :=
    LinearMap.pi fun b => (LinearMap.ker (Lb b)).subtype ∘ₗ LinearMap.proj b
  have hE : ∀ k b, E k b = (k b : ↥(t b) → ℝ) := fun _ _ => rfl
  have hEval : ∀ k b, valL t X b (E k) = 0 := fun k b => by
    rw [hvalL, hE]; exact (k b).2
  let E₁ : ((b : Fin m) → ↥(LinearMap.ker (Lb b))) →ₗ[ℝ] ↥Sol :=
    LinearMap.codRestrict Sol E fun k => mem_solSp.2 fun b => by rw [hEval, hEval]
  let E₂ : ((b : Fin m) → ↥(LinearMap.ker (Lb b))) →ₗ[ℝ] ↥(LinearMap.ker π) :=
    LinearMap.codRestrict (LinearMap.ker π) E₁ fun k => by
      show valL t X b₀ (E k) = 0
      exact hEval k b₀
  have hE₂ : Function.Injective E₂ := by
    intro k k' hkk
    have h1 : E k = E k' := congrArg (fun x => ((x : ↥Sol) : CoefSp t)) (congrArg Subtype.val hkk)
    funext b
    exact Subtype.ext (congrFun h1 b)
  have hSolW : finrank ℝ W + ∑ b, (#(t b) - r b) ≤ finrank ℝ Sol := by
    have h1 := LinearMap.finrank_range_add_finrank_ker π
    have h2 := Submodule.finrank_mono hπW
    have h3 := LinearMap.finrank_le_finrank_of_injective hE₂
    rw [Module.finrank_pi_fintype] at h3
    simp only [hker] at h3
    omega
  -- normalization of the common point
  choose a ha hwa using hw
  have hne : ∀ b, (t b).Nonempty := fun b => K.nonempty_of_mem_faces (ht b)
  have hwlast : ∀ b, w (Fin.last d) = ∑ v ∈ t b, a b v := fun b => by
    rw [hwa b, Finset.sum_apply]
    simp [liftw]
  set s := w (Fin.last d)
  have hspos : 0 < s := by
    rw [hwlast b₀]
    exact Finset.sum_pos (fun v hv => ha b₀ v hv) (hne b₀)
  let q₀ : CoefSp t := fun b v => a b v / s
  have hq₀val : ∀ b, valL t X b q₀ = s⁻¹ • w := fun b => by
    rw [hvalL, hLb, hwa b, Finset.smul_sum, ← Finset.sum_coe_sort (t b)]
    exact Finset.sum_congr rfl fun v _ => by
      simp only [q₀, smul_smul, div_eq_inv_mul, hX]
  have hq₀Sol : q₀ ∈ Sol := mem_solSp.2 fun b => by rw [hq₀val, hq₀val]
  let σ₀ : CoefSp t →ₗ[ℝ] ℝ :=
    ∑ v : ↥(t b₀), (LinearMap.proj (R := ℝ) (φ := fun _ : ↥(t b₀) => ℝ) v) ∘ₗ
      (LinearMap.proj (R := ℝ) (φ := fun j : Fin m => ↥(t j) → ℝ) b₀)
  have hσapp : ∀ q, σ₀ q = ∑ v, q b₀ v := fun q => by
    simp [σ₀, LinearMap.sum_apply]
  have hsumSol : ∀ q ∈ Sol, ∀ b, ∑ v, q b v = σ₀ q := fun q hq b => by
    rw [hσapp, ← hlast, ← hlast, (mem_solSp.1 hq) b]
  have hσq₀ : σ₀ q₀ = 1 := by
    rw [hσapp]
    simp only [q₀]
    rw [Finset.sum_coe_sort (t b₀) fun v => a b₀ v / s, ← Finset.sum_div, ← hwlast b₀,
      div_self hspos.ne']
  set Q := Sol ⊓ LinearMap.ker σ₀ with hQ
  have hSolQ : finrank ℝ Sol ≤ finrank ℝ Q + 1 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq Sol (LinearMap.ker σ₀)
    have h2 := Submodule.finrank_le (Sol ⊔ LinearMap.ker σ₀)
    have h3 := LinearMap.finrank_range_add_finrank_ker σ₀
    have h4 : finrank ℝ ↥(LinearMap.range σ₀) ≤ 1 := by
      have := Submodule.finrank_le (LinearMap.range σ₀)
      rwa [Module.finrank_self] at this
    rw [← hQ] at h1
    omega
  -- the points
  let βL : CoefSp t →ₗ[ℝ] (Fin m → 𝔼) :=
    LinearMap.pi fun j => (Fintype.linearCombination ℝ fun v : ↥(t j) => (v : 𝔼)) ∘ₗ
      LinearMap.proj j
  have hβL : ∀ q j, βL q j = ∑ v, q j v • (v : 𝔼) := fun q j => by
    simp only [βL, LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.proj_apply, Fintype.linearCombination_apply]
  let Fpt : ↥Q →ᵃ[ℝ] (Fin m → 𝔼) := (βL ∘ₗ Q.subtype).toAffineMap + AffineMap.const ℝ ↥Q (βL q₀)
  have hFpt : ∀ u, Fpt u = βL (q₀ + u) := fun u => by
    show βL u + βL q₀ = _
    rw [map_add, add_comm]
  have hmemQ : ∀ u : ↥Q, q₀ + (u : CoefSp t) ∈ Sol := fun u =>
    Submodule.add_mem _ hq₀Sol (Submodule.mem_inf.1 u.2).1
  have hsum1 : ∀ (u : ↥Q) b, ∑ v, (q₀ + (u : CoefSp t)) b v = 1 := fun u b => by
    rw [hsumSol _ (hmemQ u) b, map_add, hσq₀, LinearMap.mem_ker.1 (Submodule.mem_inf.1 u.2).2,
      add_zero]
  -- lifted vertices are independent
  have hindv : ∀ b, LinearIndependent ℝ fun v : ↥(t b) => liftw (AffineMap.id ℝ 𝔼 (v : 𝔼)) 1 :=
    fun b => linearIndependent_lift (K.indep (ht b)) (A := AffineMap.id ℝ 𝔼) (by
      intro x _ x' _ h; exact h)
  have hcoef : ∀ b (c : ↥(t b) → ℝ), ∑ v, c v = 0 → ∑ v, c v • (v : 𝔼) = 0 → c = 0 := by
    intro b c hc0 hc1
    have : ∑ v, c v • liftw (AffineMap.id ℝ 𝔼 (v : 𝔼)) 1 = 0 := by
      rw [liftw_sum]
      simp only [AffineMap.id_apply, hc1, hc0]
      funext k; simp only [liftw, Pi.zero_apply]; split_ifs <;> rfl
    funext v
    exact Fintype.linearIndependent_iff.1 (hindv b) c this v
  have hFinj : Function.Injective Fpt := by
    intro u u' huu
    rw [hFpt, hFpt] at huu
    apply Subtype.ext
    funext b
    have h1 := congrFun huu b
    rw [hβL, hβL] at h1
    have h2 := hcoef b (fun v => (q₀ + (u : CoefSp t)) b v - (q₀ + (u' : CoefSp t)) b v)
      (by rw [Finset.sum_sub_distrib, hsum1, hsum1, sub_self])
      (by simp only [sub_smul, Finset.sum_sub_distrib, h1, sub_self])
    funext v
    have := congrFun h2 v
    simp only [Pi.add_apply, Pi.zero_apply] at this
    linarith
  -- the open set of positive coefficients
  let O : Set ↥Q := ⋂ b, ⋂ v : ↥(t b), {u | 0 < q₀ b v + (u : CoefSp t) b v}
  have hO : IsOpen O := by
    refine isOpen_iInter_of_finite fun b => isOpen_iInter_of_finite fun v => ?_
    have hcont : Continuous fun u : ↥Q => (u : CoefSp t) b v :=
      ((LinearMap.proj (R := ℝ) (φ := fun _ : ↥(t b) => ℝ) v).comp
        ((LinearMap.proj (R := ℝ) (φ := fun j : Fin m => ↥(t j) → ℝ) b).comp
          Q.subtype)).continuous_of_finiteDimensional
    exact isOpen_lt continuous_const (continuous_const.add hcont)
  have h0O : (0 : ↥Q) ∈ O := by
    simp only [O, Set.mem_iInter, Set.mem_ofPred_eq, Submodule.coe_zero, Pi.zero_apply, add_zero]
    intro b v
    exact div_pos (ha b v v.2) hspos
  -- points of positive tuples lie in the open simplices
  have hopen : ∀ u ∈ O, ∀ b, Fpt u b ∈ openS (t b) := by
    intro u hu b
    have hpos : ∀ v, 0 < (q₀ + (u : CoefSp t)) b v := fun v => by
      simpa using Set.mem_iInter.1 (Set.mem_iInter.1 hu b) v
    rw [hFpt, hβL, mem_openS_iff (K.indep (ht b))]
    refine ⟨fun v => if hv : v ∈ t b then (q₀ + (u : CoefSp t)) b ⟨v, hv⟩ else 0,
      fun v hv => by simpa [hv] using hpos ⟨v, hv⟩, ?_, ?_⟩
    · rw [← hsum1 u b, ← Finset.sum_coe_sort (t b)]; simp
    · rw [← Finset.sum_coe_sort (t b)]; simp
  -- the values
  have hGval : ∀ (u : ↥Q) b, liftw (G b (Fpt u b)) 1 = valL t X b (q₀ + (u : CoefSp t)) := by
    intro u b
    rw [hFpt, hβL, hvalL, hLb, liftw_sum, hsum1 u b]
    congr 1
    rw [affine_sum (G b) univ _ (fun v : ↥(t b) => (v : 𝔼)) (hsum1 u b)]
  have hGeq : ∀ (u : ↥Q) b b', G b (Fpt u b) = G b' (Fpt u b') := fun u b b' => by
    have e := (hGval u b).trans (((mem_solSp.1 (hmemQ u)) b).trans
      ((mem_solSp.1 (hmemQ u)) b').symm |>.trans (hGval u b').symm)
    exact (liftw_injective e).1
  -- generic tuples are injective
  have hgen : ∀ᶠ u in genericFilter ↥Q,
      ∀ b b', b ≠ b' → t b = t b' → Fpt u b - Fpt u b' ≠ 0 := by
    refine Filter.eventually_all.2 fun b => Filter.eventually_all.2 fun b' => ?_
    by_cases hbb : b ≠ b' ∧ t b = t b'
    · let D : ↥Q →ᵃ[ℝ] 𝔼 := (AffineMap.proj b).comp Fpt - (AffineMap.proj b').comp Fpt
      have hD : ∀ u, D u = Fpt u b - Fpt u b' := fun u => rfl
      have hne' : ∃ u, D u ≠ 0 := by
        obtain ⟨c, hc0, i, hi⟩ : ∃ c : ↥(t b) → ℝ, ∑ v, c v • X b v = 0 ∧ ∃ i, c i ≠ 0 := by
          have := hsep b b' hbb.1 hbb.2
          rw [Fintype.linearIndependent_iff] at this
          push Not at this
          exact this
        let uc : CoefSp t := @Pi.single _ (fun j : Fin m => ↥(t j) → ℝ) _ _ b c
        have hucb : uc b = c := Pi.single_eq_same (M := fun j : Fin m => ↥(t j) → ℝ) b c
        have hucb' : uc b' = 0 :=
          Pi.single_eq_of_ne (M := fun j : Fin m => ↥(t j) → ℝ) (Ne.symm hbb.1) c
        have hucval : ∀ j, valL t X j uc = 0 := fun j => by
          by_cases hj : j = b
          · subst hj; rw [hvalL, hucb, hLb, hc0]
          · rw [hvalL, show uc j = 0 from
              Pi.single_eq_of_ne (M := fun j : Fin m => ↥(t j) → ℝ) hj c, map_zero]
        have hucQ : uc ∈ Q := by
          refine Submodule.mem_inf.2 ⟨mem_solSp.2 fun j => by rw [hucval, hucval], ?_⟩
          rw [LinearMap.mem_ker, hσapp, ← hlast, hucval]; rfl
        by_contra hall
        push Not at hall
        have e1 := hall ⟨uc, hucQ⟩
        have e0 := hall 0
        rw [hD, hFpt, map_add] at e1
        rw [hD, hFpt] at e0
        simp only [Submodule.coe_zero, add_zero, Pi.add_apply] at e0 e1
        have hβb' : βL uc b' = 0 := by rw [hβL, hucb']; simp
        have hβb : βL uc b = ∑ v, c v • (v : 𝔼) := by rw [hβL, hucb]
        have hsumc : ∑ v, c v • (v : 𝔼) = 0 := by
          rw [← hβb]
          calc βL uc b = (βL q₀ b + βL uc b - (βL q₀ b' + βL uc b')) - (βL q₀ b - βL q₀ b') +
                βL uc b' := by abel
            _ = 0 := by rw [e1, e0, hβb']; simp
        have hc1 : ∑ v, c v = 0 := by
          have := congrFun hc0 (Fin.last d)
          rw [Finset.sum_apply] at this
          simpa [hX, liftw] using this
        exact hi (congrFun (hcoef b c hc1 hsumc) i)
      filter_upwards [eventually_ne_zero_of_affine D hne'] with u hu _ _
      exact hu
    · exact Filter.Eventually.of_forall fun u h1 h2 => absurd ⟨h1, h2⟩ hbb
  -- the image lies in the multiple-point set of `h` on `R`
  have himg : ∀ u ∈ O, (∀ b b', b ≠ b' → t b = t b' → Fpt u b - Fpt u b' ≠ 0) →
      Fpt u ∈ multiSet C h R kb := by
    intro u hu hgu
    refine ⟨fun b => ⟨htC b (intrinsicInterior_subset (hopen u hu b)), htR b (hopen u hu b)⟩,
      fun b b' hbb => ?_, fun b b' => hG b b' _ _ (hopen u hu b) (hopen u hu b') (hGeq u b b')⟩
    by_contra hne'
    by_cases htt : t b = t b'
    · exact hgu b b' hne' htt (sub_eq_zero.2 hbb)
    · have h1 := hopen u hu b
      rw [hbb] at h1
      exact htt (SimplicialComplex.eq_of_mem_intrinsicInterior (ht b) (ht b') h1 (hopen u hu b'))
  have hlow := finrank_le_of_dimLE_gen Fpt hFinj hO ⟨0, h0O⟩ hgen himg (hgp m kb h2)
  have hm2 : (2 : ℤ) ≤ m := by exact_mod_cast h2
  have hfin : (finrank ℝ W + ∑ b, (#(t b) - r b) : ℤ) ≤ finrank ℝ Q + 1 := by
    exact_mod_cast hSolW.trans hSolQ
  have hgoal : ((finrank ℝ W + ∑ b, (#(t b) - r b) + m * d : ℕ) : ℤ) ≤
      ((∑ b, n (kb b) + 1 + d : ℕ) : ℤ) := by
    push_cast
    push_cast at hfin
    nlinarith [hlow, hfin]
  exact_mod_cast hgoal

/-- **Blocks of fixed carriers**, general form, over any finite index type. -/
theorem fixed_block_bound_fintype {ι : Type*} {C : ι → Set 𝔼} {n : ι → ℕ} {R : Set 𝔼}
    {h : 𝔼 → Fin d → ℝ} (hgp : GPOn C n h R) {K : SimplicialComplex ℝ 𝔼} {β : Type*}
    [Fintype β] (t : β → Finset 𝔼) (ht : ∀ b, t b ∈ K.faces) (kb : β → ι)
    (htC : ∀ b, convexHull ℝ (t b : Set 𝔼) ⊆ C (kb b)) (htR : ∀ b, openS (t b) ⊆ R)
    (G : β → 𝔼 →ᵃ[ℝ] (Fin d → ℝ))
    (hG : ∀ b b' z z', z ∈ openS (t b) → z' ∈ openS (t b') → G b z = G b' z' → h z = h z')
    (hsep : ∀ b b', b ≠ b' → t b = t b' →
      ¬ LinearIndependent ℝ fun v : ↥(t b) => liftw (G b v) 1)
    (h2 : 2 ≤ Fintype.card β) {w : Fin (d + 1) → ℝ}
    (hw : ∀ b, w ∈ RelCore.openCone (fun v => liftw (G b v) 1) (t b)) :
    finrank ℝ ↥(⨅ b, Submodule.span ℝ ((fun v => liftw (G b v) 1) '' (t b : Set 𝔼))) +
      ∑ b, (#(t b) - finrank ℝ ↥(Submodule.span ℝ ((fun v => liftw (G b v) 1) '' (t b : Set 𝔼))))
      + Fintype.card β * d ≤ ∑ b, n (kb b) + 1 + d := by
  classical
  let e : Fin (Fintype.card β) ≃ β := (Fintype.equivFin β).symm
  have := fixed_block_bound_gen hgp (K := K) (t ∘ e) (fun b => ht _) (kb ∘ e) (fun b => htC _)
    (fun b => htR _) (G ∘ e) (fun b b' z z' => hG _ _ z z')
    (fun b b' hbb htt => hsep _ _ (fun h => hbb (e.injective h)) htt) h2 (w := w) fun b => hw _
  have e1 : (⨅ b, Submodule.span ℝ ((fun v => liftw ((G ∘ e) b v) 1) '' ((t ∘ e) b : Set 𝔼))) =
      ⨅ b, Submodule.span ℝ ((fun v => liftw (G b v) 1) '' (t b : Set 𝔼)) :=
    e.iInf_comp (g := fun b => Submodule.span ℝ ((fun v => liftw (G b v) 1) '' (t b : Set 𝔼)))
  have e2 : ∑ b, (#((t ∘ e) b) - finrank ℝ ↥(Submodule.span ℝ
      ((fun v => liftw ((G ∘ e) b v) 1) '' ((t ∘ e) b : Set 𝔼)))) =
      ∑ b, (#(t b) - finrank ℝ ↥(Submodule.span ℝ ((fun v => liftw (G b v) 1) '' (t b : Set 𝔼)))) :=
    e.sum_comp (fun b => #(t b) -
      finrank ℝ ↥(Submodule.span ℝ ((fun v => liftw (G b v) 1) '' (t b : Set 𝔼))))
  have e3 : ∑ b, n ((kb ∘ e) b) = ∑ b, n (kb b) := e.sum_comp (fun b => n (kb b))
  rw [e1, e2, e3] at this
  exact this

end AdmissiblePrescribable.PLGen
