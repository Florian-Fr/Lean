module

public import AdmissiblePrescribable.PLApprox.Strong2
public import AdmissiblePrescribable.PLApprox.Transverse
public import AdmissiblePrescribable.PL.Inputs

@[expose] public section

/-!
# Strong general position of generic interpolations, from the Core Lemma

`isStrongGP_interp`: if the lattice values `Y` are generic (`Y ∈ Gen N d r m`) and transverse
(`TransverseAt (Lat N m) Y`, the Core Lemma at `Y`), then `interp m Y` is strongly in general
position (`IsStrongGP`, all `m`-fold clauses). Hence `plApprox_of_transverse :
TransverseInput d → PLApproxInput r d`. This generalises `Strong2.lean` (`m = 2`, which needs no
Core Lemma).

Proof. Fix the carriers `A₁, …, A_k` of the points `z₁, …, z_k`. Their
barycentric coordinates `q_j = ψ(z_j)|_{A_j}` lie in the solution space
`W = {q | ∑_{A_j} q_j Ŷ is independent of j}` and satisfy `∑ q₁ = 1`. Pick `C_j ⊆ A_j` with
`#C_j = min(#A_j, d + 1)`; then `Ŷ(C_j)` is independent (`Gen`), so
`q ↦ (∑_{A_{j₀}} q_{j₀} Ŷ, (q_j|_{A_j ∖ C_j})_j)` is injective on `W`, with values in
`(⋂ⱼ span Ŷ(A_j)) × ∏ⱼ ℝ^{A_j ∖ C_j}`. The Core Lemma for the carriers with `#A_j ≤ d` (pairwise
distinct, since a carrier of at most `d + 1` points carries at most one point of each image)
bounds the first factor; the positive point is the common lifted image. Altogether
`dim W ≤ ∑ #A_j - (k - 1)(d + 1)`, and the coincident tuples with these carriers lie in an affine
subspace of dimension `≤ dim W - 1 ≤ ∑ (#A_j - 1) - (k - 1) d`.
-/

noncomputable section

open Finset Module

namespace AdmissiblePrescribable

namespace PLApprox

variable {N d r m : ℕ}

/-- An open dense set of generic values. -/
theorem exists_isOpen_dense_subset_gen (hr : 1 ≤ r) (m : ℕ) :
    ∃ G : Set ((Fin N → ℤ) → Fin d → ℝ), IsOpen G ∧ Dense G ∧ G ⊆ Gen N d r m := by
  classical
  let S : Finset (Fin r → Finset (Fin N → ℤ)) := Fintype.piFinset fun _ => (Lat N m).powerset
  have hV : ∀ D : Fin r → Finset (Fin N → ℤ), ∃ V : Set ((Fin N → ℤ) → Fin d → ℝ),
      IsOpen V ∧ Dense V ∧ ∀ Y ∈ V, Adm d m D → InjD Y D := by
    intro D
    by_cases hD : Adm d m D
    · obtain ⟨s, hs1, hs2⟩ := exists_assign hr hD.2.1 hD.2.2.1 hD.2.2.2
      obtain ⟨V, hV1, hV2, hV3⟩ := dense_injD (injD_vert s hs1 hs2)
      exact ⟨V, hV1, hV2, fun Y hY _ => hV3 Y hY⟩
    · exact ⟨Set.univ, isOpen_univ, dense_univ, fun _ _ h => absurd h hD⟩
  choose V hVo hVd hVinj using hV
  refine ⟨⋂ D ∈ S, V D, isOpen_biInter_finset fun D _ => hVo D,
    dense_biInter_finset S (fun D _ => hVo D) fun D _ => hVd D, fun Y hY D hD => ?_⟩
  refine hVinj D Y (Set.mem_iInter₂.1 hY D ?_) hD
  exact Fintype.mem_piFinset.2 fun i => mem_powerset.2 (hD.1 i)

/-- **Generic and transverse interpolations approximate.** -/
theorem exists_transverse_interp (hT : TransverseInput d) (hr : 1 ≤ r) (K : Cx N)
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f K.space) {ε : ℝ} (hε : 0 < ε) :
    ∃ m > 0, ∃ Y ∈ Gen N d r m, TransverseAt (Lat N m) Y ∧
      ∀ x ∈ K.space, ‖interp m Y x - f x‖ < ε := by
  obtain ⟨m, hm, δ, hδ, happrox⟩ := exists_approx K hf hε
  let U : Set ((Fin N → ℤ) → Fin d → ℝ) :=
    ⋂ b ∈ Lat N m, {Y | ‖Y b - f (pt m b)‖ < δ}
  have hU : IsOpen U := isOpen_biInter_finset fun b _ =>
    isOpen_lt (continuous_norm.comp ((continuous_apply b).sub continuous_const)) continuous_const
  have hU0 : (fun b => f (pt m b)) ∈ U :=
    Set.mem_iInter₂.2 fun b _ => by simpa using hδ
  obtain ⟨G, hGo, hGd, hGgen⟩ := exists_isOpen_dense_subset_gen (N := N) (d := d) hr m
  obtain ⟨Y₁, hY₁U, hY₁G⟩ := hGd.inter_open_nonempty U hU ⟨_, hU0⟩
  obtain ⟨Y, ⟨hYG, hYU⟩, hYT⟩ :=
    (hT (Fin N → ℤ) (Lat N m)).inter_open_nonempty (G ∩ U) (hGo.inter hU) ⟨Y₁, hY₁G, hY₁U⟩
  exact ⟨m, hm, Y, hGgen hYG, hYT, happrox Y fun b hb _ => Set.mem_iInter₂.1 hYU b hb⟩

/-! ### The solution space for fixed carriers -/

section Fixed

variable {k : ℕ} (A : Fin k → Finset (Fin N → ℤ))

/-- Barycentric coordinates on the carriers `A j`. -/
abbrev ParM := ∀ j, ↥(A j) → ℝ

variable (m) in
/-- The tuple of points with given barycentric coordinates. -/
def linPtM : ParM A →ₗ[ℝ] (Fin k → Fin (N + 1) → ℝ) where
  toFun q j := ∑ a, q j a • pt m a
  map_add' q q' := by
    funext j; simp [add_smul, sum_add_distrib]
  map_smul' c q := by
    funext j; simp [smul_sum, smul_smul]

/-- The lifted value of the `j`-th point. -/
def sHat (Y : (Fin N → ℤ) → Fin d → ℝ) (j : Fin k) : ParM A →ₗ[ℝ] (Fin (d + 1) → ℝ) where
  toFun q := ∑ a, q j a • hatY Y a
  map_add' q q' := by simp [add_smul, sum_add_distrib]
  map_smul' c q := by simp [smul_sum, smul_smul]

/-- The total weight of the `j`-th point. -/
def wt (j : Fin k) : ParM A →ₗ[ℝ] ℝ where
  toFun q := ∑ a, q j a
  map_add' q q' := by simp [sum_add_distrib]
  map_smul' c q := by simp [mul_sum]

/-- The solution space: coordinates whose lifted values agree. -/
def solSp (Y : (Fin N → ℤ) → Fin d → ℝ) : Submodule ℝ (ParM A) where
  carrier := {q | ∀ j l, sHat A Y j q = sHat A Y l q}
  add_mem' {q q'} hq hq' j l := by simp only [map_add, hq j l, hq' j l]
  zero_mem' j l := by simp
  smul_mem' c q hq j l := by simp only [map_smul, hq j l]

variable (m) in
/-- The barycentric coordinates of a tuple of points. -/
def crdM (z : Fin k → Fin (N + 1) → ℝ) : ParM A := fun j a => ψ m a (z j)

variable {A}

theorem linPtM_crdM (hm : 0 < m) {z : Fin k → Fin (N + 1) → ℝ} (hz : ∀ j, z j ∈ Simplex N)
    (hA : ∀ j, carrierL m (z j) = A j) : linPtM m A (crdM m A z) = z := by
  funext j
  change ∑ a : ↥(A j), ψ m a (z j) • pt m a = z j
  rw [sum_coe_carrierL hm (hA j), sum_ψ_smul_pt hm (hz j)]

theorem sHat_crdM (hm : 0 < m) (Y : (Fin N → ℤ) → Fin d → ℝ) {z : Fin k → Fin (N + 1) → ℝ}
    (hz : ∀ j, z j ∈ Simplex N) (hA : ∀ j, carrierL m (z j) = A j) (j : Fin k) :
    sHat A Y j (crdM m A z) = liftw (interp m Y (z j)) 1 := by
  change ∑ a : ↥(A j), ψ m a (z j) • hatY Y a = _
  rw [sum_coe_carrierL hm (hA j), ← sum_carrierL, sum_carrierL_hatY Y (hz j)]

theorem wt_crdM (hm : 0 < m) {z : Fin k → Fin (N + 1) → ℝ} (hz : ∀ j, z j ∈ Simplex N)
    (hA : ∀ j, carrierL m (z j) = A j) (j : Fin k) : wt A j (crdM m A z) = 1 := by
  change ∑ a : ↥(A j), ψ m a (z j) = 1
  have h1 := sum_coe_carrierL hm (hA j) (fun _ => (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at h1
  rw [h1, sum_ψ (hz j)]

theorem crdM_mem_solSp (hm : 0 < m) (Y : (Fin N → ℤ) → Fin d → ℝ)
    {z : Fin k → Fin (N + 1) → ℝ} (hz : ∀ j, z j ∈ Simplex N)
    (hA : ∀ j, carrierL m (z j) = A j) (hzz : ∀ j l, interp m Y (z j) = interp m Y (z l)) :
    crdM m A z ∈ solSp A Y := fun j l => by
  rw [sHat_crdM hm Y hz hA, sHat_crdM hm Y hz hA, hzz j l]

/-- Sums over the subtype `↥(A j)` as sums over `A j`. -/
theorem sum_subtype_ext {M : Type*} [AddCommGroup M] [Module ℝ M] {S : Finset (Fin N → ℤ)}
    (q : ↥S → ℝ) (F : (Fin N → ℤ) → M) :
    ∑ a : ↥S, q a • F a = ∑ b ∈ S, (if h : b ∈ S then q ⟨b, h⟩ else 0) • F b := by
  rw [← sum_coe_sort S]
  exact sum_congr rfl fun b _ => by simp [b.2]

/-- **Dimension of the solution space.** -/
theorem finrank_solSp_le (hm : 0 < m) (hr : 2 ≤ r) {Y : (Fin N → ℤ) → Fin d → ℝ}
    (hY : Y ∈ Gen N d r m) (hT : TransverseAt (Lat N m) Y) (hAL : ∀ j, A j ⊆ Lat N m)
    {z : Fin k → Fin (N + 1) → ℝ} (hz : ∀ j, z j ∈ Simplex N) (hA : ∀ j, carrierL m (z j) = A j)
    (hinj : Function.Injective z) (hzz : ∀ j l, interp m Y (z j) = interp m Y (z l))
    (j₀ : Fin k) :
    (finrank ℝ (solSp A Y) : ℤ) ≤ ∑ j, (#(A j) : ℤ) - ((k : ℤ) - 1) * (d + 1) := by
  classical
  -- independent subsets of the carriers
  have hC : ∀ j, ∃ C ⊆ A j, #C = min (#(A j)) (d + 1) := fun j =>
    exists_subset_card_eq (min_le_left _ _)
  choose C hCA hCc using hC
  -- the spans and their intersection
  set V : Fin k → Submodule ℝ (Fin (d + 1) → ℝ) :=
    fun j => Submodule.span ℝ ((fun u => liftw (Y u) 1) '' (A j : Set (Fin N → ℤ))) with hVdef
  have hsV : ∀ j (q : ParM A), sHat A Y j q ∈ V j := fun j q =>
    Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, a.2, rfl⟩)
  -- the injective map
  let E1 : solSp A Y →ₗ[ℝ] ↥(⨅ j, V j) :=
    LinearMap.codRestrict _ ((sHat A Y j₀).comp (solSp A Y).subtype) fun q =>
      Submodule.mem_iInf _ |>.2 fun j => by
        have := hsV j q.1
        rwa [show sHat A Y j q.1 = sHat A Y j₀ q.1 from q.2 j j₀] at this
  let E2 : solSp A Y →ₗ[ℝ] (∀ j, ↥(A j \ C j) → ℝ) :=
    { toFun := fun q j c => q.1 j ⟨c, (mem_sdiff.1 c.2).1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinjE : Function.Injective (E1.prod E2) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨q, hq⟩ hq0
    rw [LinearMap.mem_ker] at hq0
    have h1 := congrArg Prod.fst hq0
    have h2 := congrArg Prod.snd hq0
    have hs0 : sHat A Y j₀ q = 0 := by
      have := congrArg Subtype.val h1
      simpa [E1] using this
    have hoff : ∀ j (a : ↥(A j)), a.1 ∉ C j → q j a = 0 := fun j a ha => by
      have := congrFun (congrFun h2 j) ⟨a.1, mem_sdiff.2 ⟨a.2, ha⟩⟩
      simpa [E2] using this
    ext j a
    have hsj : sHat A Y j q = 0 := (hq j j₀).trans hs0
    let c : (Fin N → ℤ) → ℝ := fun b => if h : b ∈ A j then q j ⟨b, h⟩ else 0
    have hsum : ∑ b ∈ C j, c b • hatY Y b = 0 := by
      rw [← hsj]
      change _ = ∑ a : ↥(A j), q j a • hatY Y a
      rw [sum_subtype_ext (q j) (hatY Y)]
      show ∑ b ∈ C j, c b • hatY Y b = ∑ b ∈ A j, c b • hatY Y b
      refine sum_subset (hCA j) fun b hbA hbC => ?_
      simp only [c, hbA, ↓reduceDIte]
      rw [hoff j ⟨b, hbA⟩ hbC, zero_smul]
    have hz0 := hatY_indep hr hY ((hCA j).trans (hAL j)) ((hCc j).le.trans (min_le_right _ _))
      c hsum
    by_cases haC : a.1 ∈ C j
    · have := hz0 a.1 haC
      simpa [c, a.2] using this
    · simpa using hoff j a haC
  have hle := LinearMap.finrank_le_finrank_of_injective hinjE
  rw [Module.finrank_prod, Module.finrank_pi_fintype] at hle
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle
  -- the Core Lemma for the small carriers
  set κ := {j : Fin k // #(A j) ≤ d}
  have hTκ := hT κ (fun j => A j.1) (fun j => hAL j.1) (fun i j hij => by
      by_contra hne
      have hne' : z i.1 ≠ z j.1 := fun h => hne (Subtype.ext (hinj h))
      refine hne' (eq_of_card_union_le hm hr hY (hz _) (hz _) (hzz _ _) ?_)
      rw [hA, hA, show A i.1 = A j.1 from hij, union_self]
      exact j.2.trans (Nat.le_succ d))
    (fun j => j.2)
    ⟨liftw (interp m Y (z j₀)) 1, fun j => ⟨fun b => ψ m b (z j.1), fun u hu => by
        rw [← hA j.1] at hu
        exact (mem_filter.1 hu).2, by
        have := sHat_crdM hm Y hz hA j.1
        change ∑ a : ↥(A j.1), ψ m a (z j.1) • hatY Y a = _ at this
        rw [sum_coe_sort (A j.1) (fun a => ψ m a (z j.1) • hatY Y a)] at this
        rw [show (fun u => ψ m u (z j.1) • liftw (Y u) 1) = fun a => ψ m a (z j.1) • hatY Y a
          from rfl, this, hzz]⟩⟩
  have hInf : (⨅ j, V j) ≤ ⨅ j : κ, V j.1 := le_iInf fun j => iInf_le _ j.1
  have hInfle := Submodule.finrank_mono hInf
  -- arithmetic
  have hsplit : ∀ F : Fin k → ℤ, ∑ j, F j =
      ∑ j : κ, F j.1 + ∑ j ∈ univ.filter (fun j => ¬ #(A j) ≤ d), F j := fun F => by
    rw [← sum_filter_add_sum_filter_not univ (fun j => #(A j) ≤ d)]
    congr 1
    exact sum_subtype _ (fun j => by simp) F
  have hcardκ : (Fintype.card κ : ℤ) + #(univ.filter fun j : Fin k => ¬ #(A j) ≤ d) = k := by
    rw [Fintype.card_subtype]
    exact_mod_cast (by
      rw [card_filter_add_card_filter_not]; simp)
  have hsd : ∀ j, (#(A j \ C j) : ℤ) = #(A j) - min (#(A j)) (d + 1) := fun j => by
    rw [card_sdiff_of_subset (hCA j), hCc j]
    push_cast [Nat.cast_sub (min_le_left _ _)]
    ring
  have hsmall : ∀ j : κ, (#(A j.1 \ C j.1) : ℤ) = 0 := fun j => by
    rw [hsd]; have := j.2; simp [min_eq_left (by omega : #(A j.1) ≤ d + 1)]
  have hbig : ∀ j ∈ univ.filter (fun j : Fin k => ¬ #(A j) ≤ d),
      (#(A j \ C j) : ℤ) = #(A j) - (d + 1) := fun j hj => by
    rw [hsd]; have := (mem_filter.1 hj).2
    rw [min_eq_right (by omega : d + 1 ≤ #(A j))]; push_cast; ring
  have e1 := hsplit (fun j => (#(A j \ C j) : ℤ))
  have e2 := hsplit (fun j => (#(A j) : ℤ))
  simp only [hsmall, sum_const_zero, zero_add] at e1
  rw [sum_congr rfl hbig, sum_sub_distrib, sum_const, nsmul_eq_mul] at e1
  have hle' : (finrank ℝ (solSp A Y) : ℤ) ≤
      finrank ℝ ↥(⨅ j, V j) + ∑ j, (#(A j \ C j) : ℤ) := by exact_mod_cast hle
  have hInfle' : (finrank ℝ ↥(⨅ j, V j) : ℤ) ≤ finrank ℝ ↥(⨅ j : κ, V j.1) := by
    exact_mod_cast hInfle
  have hTκ' : (finrank ℝ ↥(⨅ j : κ, V j.1) : ℤ) + ((Fintype.card κ : ℤ) - 1) * (d + 1) ≤
      ∑ j : κ, (#(A j.1) : ℤ) := hTκ
  rw [e2]
  rw [e1] at hle'
  nlinarith [hcardκ]

end Fixed

/-- **Fixed carriers.** The coincident `k`-tuples with carriers `A` lie in one affine subspace of
dimension `≤ ∑ dim ρⱼ - (k - 1) d`. -/
theorem dimLE_pieceM (hm : 0 < m) (hr : 2 ≤ r) {Y : (Fin N → ℤ) → Fin d → ℝ}
    (hY : Y ∈ Gen N d r m) (hT : TransverseAt (Lat N m) Y) {k : ℕ}
    (ρ : Fin k → Finset (Fin (N + 1))) (A : Fin k → Finset (Fin N → ℤ)) :
    DimLE {z | z ∈ coinSet (interp m Y) ρ ∧ ∀ j, carrierL m (z j) = A j}
      (∑ j, ((#(ρ j) : ℤ) - 1) - ((k : ℤ) - 1) * d) := by
  classical
  rcases Set.eq_empty_or_nonempty
      {z | z ∈ coinSet (interp m Y) ρ ∧ ∀ j, carrierL m (z j) = A j} with
    he | ⟨z₀, ⟨hface, hinj, hcoin⟩, hA⟩
  · rw [he]; exact dimLE_empty _
  have hS : ∀ j, z₀ j ∈ Simplex N := fun j => (hface j).1
  have hAL : ∀ j, A j ⊆ Lat N m := fun j => hA j ▸ carrierL_subset_Lat _
  have hcA : ∀ j, #(A j) ≤ #(ρ j) := fun j => hA j ▸ card_carrierL_le hm (hface j)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine dimLE_of_subset (P := AffineSubspace.mk' z₀ ⊥) (fun z _ => ?_) ?_
    · rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Subsingleton.elim (z - z₀) 0]
      exact Submodule.zero_mem _
    · rw [AffineSubspace.direction_mk', finrank_bot]; simp
  let j₀ : Fin k := ⟨0, hk⟩
  have hW := finrank_solSp_le hm hr hY hT hAL hS hA hinj hcoin j₀
  -- the normalisation `∑ q_{j₀} = 1` cuts one dimension
  set W := solSp A Y
  set W' := W ⊓ LinearMap.ker (wt A j₀)
  have hlt : W' < W := by
    refine lt_of_le_of_ne inf_le_left fun h => ?_
    have h0 : crdM m A z₀ ∈ W := crdM_mem_solSp hm Y hS hA hcoin
    rw [← h] at h0
    have := (Submodule.mem_inf.1 h0).2
    rw [LinearMap.mem_ker, wt_crdM hm hS hA] at this
    exact one_ne_zero this
  have hW' := Submodule.finrank_lt_finrank_of_lt hlt
  refine dimLE_of_subset (P := AffineSubspace.mk' z₀ (W'.map (linPtM m A))) ?_ ?_
  · rintro z ⟨⟨hzf, -, hzc⟩, hzA⟩
    have hzS : ∀ j, z j ∈ Simplex N := fun j => (hzf j).1
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
    refine ⟨crdM m A z - crdM m A z₀, ⟨W.sub_mem (crdM_mem_solSp hm Y hzS hzA hzc)
      (crdM_mem_solSp hm Y hS hA hcoin), ?_⟩, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, wt_crdM hm hzS hzA, wt_crdM hm hS hA,
        sub_self]
    · rw [map_sub, linPtM_crdM hm hzS hzA, linPtM_crdM hm hS hA]
  · rw [AffineSubspace.direction_mk']
    have h1 := Submodule.finrank_map_le (linPtM m A) W'
    have h2 : ∑ j, ((#(A j) : ℤ) - 1) ≤ ∑ j, ((#(ρ j) : ℤ) - 1) :=
      sum_le_sum fun j _ => by have := hcA j; omega
    rw [sum_sub_distrib] at h2
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
    have : (finrank ℝ ↥(W'.map (linPtM m A)) : ℤ) + 1 ≤ finrank ℝ W := by
      exact_mod_cast (h1.trans_lt hW')
    nlinarith

/-- **Generic transverse interpolations are strongly in general position.** -/
theorem isStrongGP_interp (hm : 0 < m) (hr : 2 ≤ r) (K : Cx N) {Y : (Fin N → ℤ) → Fin d → ℝ}
    (hY : Y ∈ Gen N d r m) (hT : TransverseAt (Lat N m) Y) : IsStrongGP K (interp m Y) := by
  classical
  intro k ρ _ _
  refine (DimLE.biUnion (Fintype.piFinset fun _ : Fin k => (Lat N m).powerset).finite_toSet
    fun A _ => dimLE_pieceM hm hr hY hT ρ A).mono ?_ le_rfl
  intro z hz
  simp only [Set.mem_iUnion]
  exact ⟨fun j => carrierL m (z j), by simp [carrierL_subset_Lat], hz, fun _ => rfl⟩

end PLApprox

/-- **`PLApproxInput` from the Core Lemma.** General-position approximation with strong general
position, assuming only the Core Lemma `TransverseInput d` (proved: `transverseInput`). -/
theorem plApprox_of_transverse {r d : ℕ} (hT : TransverseInput d) : PLApproxInput r d := by
  intro dd hr hdd N K f hf ε hε
  obtain ⟨m, hm, Y, hY, hYT, happrox⟩ :=
    PLApprox.exists_transverse_interp (r := r) hT (by omega) K hf hε
  exact ⟨PLApprox.interp m Y, PLApprox.isGP_interp hm hr hdd K hY,
    PLApprox.isStrongGP_interp hm hr K hY hYT, happrox⟩

end AdmissiblePrescribable

end
