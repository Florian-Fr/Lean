module

public import TopComb.MW.Global.Step

@[expose] public section

/-!
# The cell step: assembly

`HInv.step`: from the invariant for `S` and `f`, a cell `σ ∉ S` of minimal dimension and the Ball
data of `σ`, a new map `f₁` with the invariant for `S ∪ 𝔖_r·σ`.

* `fr_mem_Ydel_of_mem_cellUnion` is [Sk17, (4.1.2)]: a homotopy supported in `f⁻¹β` with values
  in `β` creates no `r`-fold point on the cells already handled.
* `fr_chart'_mem_Ydel_of_collar` is the properness argument: a map equal to `f` off
  `int Nᵢ` and mapping `int Nᵢ` into `int β` has no `r`-fold point on `σ^× − int N^×`.
* `family_rFoldFree_of_lt` is general position for `w < 0`: then `f` has no `r`-fold point on
  `σ^×` (`IsStrongGP`).
-/

namespace TopComb.MW

open Set Metric TopComb
open Finset (card)

variable {r N d : ℕ} {K : Cx N} {dd : Fin r → ℕ} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
  {σ : Fin r → Finset (Fin (N + 1))} {S : Finset (Fin r → Finset (Fin (N + 1)))}

/-- **[Sk17, (4.1.2)]**: no new `r`-fold points on the cells already handled. -/
theorem fr_mem_Ydel_of_mem_cellUnion (D : BallData K f σ) (hσ : IsPiCell K dd σ) (hσS : σ ∉ S)
    (hS : ∀ τ ∈ S, IsPiCell K dd τ) (hSe : ∀ τ ∈ S, ∀ π : Equiv.Perm (Fin r), tupAct π τ ∈ S)
    (hinit : ∀ τ ∈ S, ∀ ν, IsPiCell K dd ν → ν ∉ S → prodDim τ ≤ prodDim ν)
    (hfE : MapsTo (fr f) (cellUnion S) (Ydel r d)) {φ : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hout : ∀ x, f x ∉ D.β → φ x = f x) (hin : ∀ x ∈ K.space, f x ∈ D.β → φ x ∈ D.β) :
    MapsTo (fr φ) (cellUnion S) (Ydel r d) := by
  intro x hx
  obtain ⟨τ, hτS, hxτ⟩ := mem_iUnion₂.1 hx
  have hτ := hS τ hτS
  have horb : ∀ π : Equiv.Perm (Fin r), τ ≠ tupAct π σ := by
    intro π e
    apply hσS
    have := hSe τ hτS π⁻¹
    rwa [e, tupAct_inv_tupAct] at this
  obtain ⟨j, hj⟩ := exists_free_factor hσ hτ (hinit τ hτS σ hσ hσS) horb
  have hfj : f (x j) ∉ D.β := D.away (τ j) (hτ.1 j) hj (x j) (hxτ j)
  by_contra hall
  simp only [Ydel, Set.mem_ofPred_eq, not_exists, not_not, fr] at hall
  have hl : ∀ l, φ (x l) = f (x l) := by
    intro l
    by_cases hl : f (x l) ∈ D.β
    · have h1 := hin (x l) (cellSet_subset_space hτ hxτ l) hl
      rw [hall l j, hout _ hfj] at h1
      exact absurd h1 hfj
    · exact hout _ hl
  obtain ⟨a, b, hab⟩ := hfE hx
  exact hab (by simpa [fr, hl] using hall a b)

/-- **No `r`-fold points on the collar.** -/
theorem fr_chart'_mem_Ydel_of_collar (D : BallData K f σ) {φ : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hout : ∀ i, ∀ x ∈ face (σ i), f x ∉ interior D.β → φ x = f x)
    (hin : ∀ i, ∀ x ∈ face (σ i), f x ∈ interior D.β → φ x ∈ interior D.β)
    {u : CubeSp (dims σ)} (hu : u ∈ collar (CubeSp (dims σ))) : fr φ (D.chart' u) ∈ Ydel r d := by
  have hub : u ∈ closedBall (0 : CubeSp (dims σ)) 1 := collar_subset_closedBall hu
  set x := D.chart' u
  have hx : x ∈ cellSet σ := D.chart'_mapsTo hub
  have hnot : ¬ ∀ i, f (x i) ∈ interior D.β := by
    rw [← D.norm_chart_lt_half_iff hx, D.chart_chart' hub]
    exact not_lt.2 hu.1
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  by_contra hall
  simp only [Ydel, Set.mem_ofPred_eq, not_exists, not_not, fr] at hall
  have hl : ∀ l, φ (x l) = f (x l) := by
    intro l
    by_cases hl : f (x l) ∈ interior D.β
    · have h1 := hin l (x l) (hx l) hl
      rw [hall l i, hout i (x i) (hx i) hi] at h1
      exact absurd h1 hi
    · exact hout l (x l) (hx l) hl
  have hfeq : ∀ a b, f (x a) = f (x b) := fun a b => by rw [← hl a, ← hl b]; exact hall a b
  exact hi (D.core x hx hfeq i)

/-- **General position for `w < 0`**: the family `F` has no `r`-fold point. -/
theorem family_rFoldFree_of_lt (D : BallData K f σ) (hr : 2 ≤ r) (hσ : IsPiCell K dd σ)
    (hsgp : IsStrongGP K f) (hw : ¬ (r - 1) * d ≤ ∑ i, dims σ i) : RFoldFree D.family := by
  intro v hv
  by_contra hall
  simp only [not_exists, not_not, BallData.family] at hall
  set z : Fin r → Fin (N + 1) → ℝ := fun j => D.g j (v j)
  have hvj : ∀ j, v j ∈ Cube (dims σ j) := fun j => BallData.mem_cube_of_closedBall hv j
  have hzβ : ∀ j, f (z j) ∈ D.β := fun j => (D.g_mapsTo j (hvj j)).2
  have hz : z ∈ coinSet f σ := by
    refine ⟨fun j => D.g_mem_face (hvj j), fun j k hjk => ?_, fun j k =>
      D.h_injOn (hzβ j) (hzβ k) (hall j k)⟩
    by_contra hne
    obtain ⟨a, ha⟩ := supp_nonempty_of_mem_Simplex (D.g_mem_face (hvj j)).1
    have hk : z j ∈ face (σ k) := hjk ▸ D.g_mem_face (hvj k)
    exact Finset.disjoint_left.1 (hσ.2.1 j k hne) ((D.g_mem_face (hvj j)).2 ha) (hk.2 ha)
  have hdim := hsgp r σ hr hσ.1
  have hneg : (∑ j, ((card (σ j) : ℤ) - 1) - ((r : ℤ) - 1) * d) < 0 := by
    have hcast : ∑ j, ((card (σ j) : ℤ) - 1) = ((∑ j, dims σ j : ℕ) : ℤ) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      have := Finset.card_pos.2 (hσ.nonempty j)
      unfold dims; omega
    have hr' : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
    push Not at hw
    have h1 : ((∑ j, dims σ j : ℕ) : ℤ) < ((r - 1 : ℕ) : ℤ) * d := by exact_mod_cast hw
    rw [hcast]
    rw [hr'] at h1
    linarith
  have := hdim.eq_empty hneg
  rw [this] at hz
  exact hz

/-- Concatenation preserves equivariance (at times in `[0,1]`). -/
theorem htpyConcat_equiv {X α : Type*} {K₁ K₂ : ℝ → X → α} {S : Set X} {a : X → X} {b : α → α}
    (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, K₁ t (a x) = b (K₁ t x))
    (h₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, K₂ t (a x) = b (K₂ t x)) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, htpyConcat K₁ K₂ t (a x) = b (htpyConcat K₁ K₂ t x) := by
  intro t ht x hx
  unfold htpyConcat
  split_ifs with h
  · exact h₁ _ ⟨by linarith [ht.1], by linarith⟩ x hx
  · exact h₂ _ ⟨by linarith, by linarith [ht.2]⟩ x hx

theorem continuous_tupAct (π : Equiv.Perm (Fin r)) {α : Type*} [TopologicalSpace α] :
    Continuous (tupAct π : (Fin r → α) → Fin r → α) :=
  continuous_pi fun _ => continuous_apply _

/-- **The cell step.** -/
theorem HInv.step {Reg : FamilyClass r d} (hReg : Reg.HasPL) (ld : LocalDisjunctionStmt r d Reg)
    (lr : LocalRealizationStmt r d Reg) (hr : 2 ≤ r) {k : ℕ}
    (hk : (r + 1) * k + 3 ≤ r * d) (hkd : k + 3 ≤ d) (hK : ∀ τ ∈ K.faces, card τ ≤ k + 1)
    {g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ}
    (hg : IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) (hI : HInv K dd g S f)
    (hsgp : IsStrongGP K f) (hσ : IsPiCell K dd σ) (hσS : σ ∉ S) (hmono : Monotone (dims σ))
    (hmin : ∀ τ, IsPiCell K dd τ → τ ∉ S → prodDim σ ≤ prodDim τ) (D : BallData K f σ) :
    ∃ f₁, HInv K dd g (S ∪ Finset.univ.image fun π : Equiv.Perm (Fin r) => tupAct π σ) f₁ := by
  classical
  obtain ⟨H, hH, hH0, hH1, hHe⟩ := hI.hom
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hσK := hσ.1
  have hdisj := hσ.2.1
  have hfface : ∀ i, ContinuousOn f (face (σ i)) := fun i =>
    hI.cont.mono (K.face_subset_space (hσK i))
  have hW : WhitneyRange r d (dims σ) := by
    intro i
    have hd : ∀ j, dims σ j ≤ k := fun j => by have := hK _ (hσK j); unfold dims; omega
    have hs : ∑ j, dims σ j ≤ r * k := by
      calc ∑ j, dims σ j ≤ ∑ _j : Fin r, k := Finset.sum_le_sum fun j _ => hd j
        _ = r * k := by simp
    have := hd i
    nlinarith
  have hbdE : ∀ u ∈ sphere (0 : CubeSp (dims σ)) 1, D.chart' u ∈ cellUnion S := by
    intro u hu
    have hub := sphere_subset_closedBall hu
    have hx := D.chart'_mapsTo hub
    refine mem_cellUnion_of_bd hσ hmin hx ((D.norm_chart_eq_one_iff hx).1 ?_)
    rw [D.chart_chart' hub]; exact mem_sphere_zero_iff_norm.1 hu
  have hfE : MapsTo (fr f) (cellUnion S) (Ydel r d) := fun x hx => by
    rw [← hH1 x hx]; exact hH.mapsTo 1 hI1 hx
  have hEsp : ∀ x ∈ cellUnion S, ∀ i, x i ∈ K.space := by
    intro x hx i
    obtain ⟨τ, hτS, hxτ⟩ := mem_iUnion₂.1 hx
    exact cellSet_subset_space (hI.cells τ hτS) hxτ i
  have hchsp : ∀ u ∈ closedBall (0 : CubeSp (dims σ)) 1, ∀ i, D.chart' u i ∈ K.space :=
    fun u hu i => cellSet_subset_space hσ (D.chart'_mapsTo hu) i
  have hfB : ContinuousOn (fun u => fr f (D.chart' u)) (closedBall 0 1) :=
    continuousOn_pi.2 fun i => (hfface i).comp ((continuous_apply i).comp_continuousOn
      D.continuousOn_chart') fun u hu => D.chart'_mapsTo hu i
  -- preparation (K1–K3)
  obtain ⟨KA, hKA, hKA0, hKAS, hKAA, hKAh⟩ := exists_prep (U := CubeSp (dims σ)) D.ρ_pos
    D.ball_subset D.star (g := fun u => g (D.chart' u)) (f₀ := fun u => fr f (D.chart' u))
    (H := fun t u => H t (D.chart' u))
    (hg.continuousOn.comp D.continuousOn_chart' fun u hu =>
      cellSet_subset_PiK hσ (D.chart'_mapsTo hu))
    (fun u hu => SW_subset_Ydel (by omega) (hg.mapsTo (cellSet_subset_PiK hσ (D.chart'_mapsTo hu))))
    hfB (fun u hu => fr_chart'_mem_Ydel_of_collar D (fun _ _ _ _ => rfl) (fun _ _ _ h => h) hu)
    (fun u hu i => (D.Λ'_mem_Nset (BallData.mem_cube_of_mem_closedBall (by norm_num)
      (sphere_subset_closedBall hu) i)).2)
    (hH.comp_right (D.continuousOn_chart'.mono sphere_subset_closedBall) hbdE)
    (fun u hu => hH0 _ (hbdE u hu)) (fun u hu => hH1 _ (hbdE u hu))
  -- the local step
  have hcod : ∀ i, dims σ i + 3 ≤ d := fun i => by
    have := hK _ (hσK i); unfold dims; omega
  obtain ⟨L, Q, hLc, hLp, hL0, hLb, hL1, hQ, hQ0, hQS, hQ1⟩ := D.exists_local hReg ld lr hr hmono hW hcod
    (family_rFoldFree_of_lt D hr hσ hsgp) hfface (Ψ0 := KA 1)
    ((hKA.continuousOn_slice hI1).mono closedBall_half_subset) hKAh
    (fun u hu => hKAA u (sphere_half_subset_collar hu))
  -- completion
  obtain ⟨ft, hftc, hft0, hftout, hftβ, hftN⟩ := D.exists_completion hI.cont hσK hdisj L hLc
    (fun t ht i => (hLp t ht i).2.1) hL0 hLb
  have hF1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ∀ x ∈ face (σ i), f x ∉ interior D.β → ft t x = f x := by
    intro t ht i x hx hfx
    by_cases hβ : f x ∈ D.β
    · have hN : x ∈ D.Nset i := ⟨hx, hβ⟩
      rw [hftN t ht i x hN, hLb t ht i (mem_sphere_zero_iff_norm.2 (D.norm_g'_eq_one hN hfx)),
        D.family_g' hN, D.h'_h _ hβ]
    · exact hftout t x hβ
  have hF2 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ∀ x ∈ face (σ i), f x ∈ interior D.β →
      ft t x ∈ interior D.β := by
    intro t ht i x hx hfx
    have hN : x ∈ D.Nset i := ⟨hx, interior_subset hfx⟩
    rw [hftN t ht i x hN]
    have hu := D.g'_mapsTo i hN
    have hlt : ‖D.g' i x‖ < 1 := (D.g_lt i _ hu).2 (by rw [D.g_g' i x hx hN.2]; exact hfx)
    have hLm := (hLp t ht i).2.1 hu
    have hLlt : ‖L t i (D.g' i x)‖ < 1 := by
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 hLm) fun h => ?_
      have := ((hLp t ht i).2.2 _ hu).1 (mem_sphere_zero_iff_norm.2 h)
      rw [mem_sphere_zero_iff_norm] at this; linarith
    have := (D.h_lt _ (D.h'_mapsTo hLm)).1
    rw [D.h_h' _ hLm] at this
    exact this hLlt
  -- the homotopy on `E`
  have hftE : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (fr (ft t)) (cellUnion S) (Ydel r d) := fun t ht =>
    fr_mem_Ydel_of_mem_cellUnion D hσ hσS hI.cells hI.equiv hI.initial hfE (hftout t)
      (fun x _ h => hftβ t ht x h)
  have hFt : IsHtpy (fun t => fr (ft t)) (cellUnion S) (Ydel r d) := by
    refine ⟨continuousOn_pi.2 fun i => hftc.comp (continuous_fst.continuousOn.prodMk
      ((continuous_apply i).comp continuous_snd).continuousOn) fun p hp => ⟨hp.1, hEsp p.2 hp.2 i⟩,
      hftE⟩
  have hfr : IsHtpy (fun _ => fr f) (cellUnion S) (Ydel r d) :=
    isHtpy_const (continuousOn_pi.2 fun i => hI.cont.comp (continuous_apply i).continuousOn
      fun x hx => hEsp x hx i) hfE
  set HE := htpyConcat (htpyConcat (htpyConcat H fun _ => fr f) fun _ => fr f) fun t => fr (ft t)
  have hHE : IsHtpy HE (cellUnion S) (Ydel r d) :=
    ((hH.concat hfr (fun x hx => hH1 x hx) (isClosed_cellUnion S)).concat hfr
      (fun _ _ => by rw [htpyConcat_one]) (isClosed_cellUnion S)).concat hFt (fun x hx => by
        funext i; simp [fr, hft0 _ (hEsp x hx i)]) (isClosed_cellUnion S)
  have hHEe : ∀ t ∈ Icc (0 : ℝ) 1, ∀ π : Equiv.Perm (Fin r), ∀ x ∈ cellUnion S,
      HE t (tupAct π x) = tupAct π (HE t x) := fun t ht π =>
    htpyConcat_equiv (htpyConcat_equiv (htpyConcat_equiv (fun t ht x hx => hHe t ht π x hx)
      (fun _ _ _ _ => rfl)) fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) t ht
  -- the model homotopy on the cell
  let Kfin : ℝ → CubeSp (dims σ) → Fin r → Fin d → ℝ := fun t u =>
    if ‖u‖ ≤ 1 / 2 then Q t u else fr (ft t) (D.chart' u)
  have hQft : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ closedBall (0 : CubeSp (dims σ)) (1 / 2),
      (fun i => D.h' (L t i (D.trans' u i))) = fr (ft t) (D.chart' u) := by
    intro t ht u hu
    funext i
    show _ = ft t (D.Λ' i (u i))
    rw [hftN t ht i _ (D.Λ'_mem_Nset (BallData.mem_cube_of_mem_closedBall (by norm_num) hu i))]
    rfl
  have hKfinin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ closedBall (0 : CubeSp (dims σ)) (1 / 2),
      Kfin t u = Q t u := fun t _ u hu => by
    simp only [Kfin, mem_closedBall_zero_iff.1 hu, ↓reduceIte]
  have hKfinout : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ collar (CubeSp (dims σ)),
      Kfin t u = fr (ft t) (D.chart' u) := by
    intro t ht u hu
    simp only [Kfin]
    split_ifs with h
    · have hS : u ∈ sphere (0 : CubeSp (dims σ)) (1 / 2) :=
        mem_sphere_zero_iff_norm.2 (le_antisymm h hu.1)
      rw [hQS t ht u hS, hQft t ht u (sphere_subset_closedBall hS)]
    · rfl
  have hout : IsHtpy (fun t u => fr (ft t) (D.chart' u)) (collar (CubeSp (dims σ)))
      (Ydel r d) := by
    refine ⟨continuousOn_pi.2 fun i => hftc.comp (continuous_fst.continuousOn.prodMk
      ((continuous_apply i).comp_continuousOn (D.continuousOn_chart'.comp
        continuous_snd.continuousOn (mapsTo_prod_snd.mono_right collar_subset_closedBall))))
      fun p hp => ⟨hp.1, hchsp _ (collar_subset_closedBall hp.2) i⟩,
      fun t ht u hu => fr_chart'_mem_Ydel_of_collar D (hF1 t ht) (hF2 t ht) hu⟩
  have hKfin : IsHtpy Kfin (closedBall 0 1) (Ydel r d) := by
    rw [closedBall_eq_union_collar]
    exact (hQ.congr hKfinin).union (hout.congr hKfinout) isClosed_closedBall isClosed_collar
  have hKm := hKA.concat hKfin (fun u hu => by
    rw [closedBall_eq_union_collar] at hu
    rcases hu with hu | hu
    · rw [hKfinin 0 ⟨le_rfl, zero_le_one⟩ u hu, hQ0 u hu]
    · rw [hKfinout 0 ⟨le_rfl, zero_le_one⟩ u hu, hKAA u hu]
      funext i
      simp [fr, hft0 _ (hchsp u (collar_subset_closedBall hu) i)]) isClosed_closedBall
  set Km := htpyConcat KA Kfin
  have hKm1 : ∀ u ∈ closedBall (0 : CubeSp (dims σ)) 1, Km 1 u = fr (ft 1) (D.chart' u) := by
    intro u hu
    simp only [Km, htpyConcat_one]
    rw [closedBall_eq_union_collar] at hu
    rcases hu with hu | hu
    · rw [hKfinin 1 hI1 u hu, hQ1 u hu, hQft 1 hI1 u hu]
    · exact hKfinout 1 hI1 u hu
  have hKmS : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ sphere (0 : CubeSp (dims σ)) 1,
      Km t u = HE t (D.chart' u) :=
    htpyConcat_eq (L₁ := fun t u => htpyConcat (htpyConcat H fun _ => fr f) (fun _ => fr f) t
      (D.chart' u)) (L₂ := fun t u => fr (ft t) (D.chart' u)) (fun t ht u hu => hKAS t ht u hu)
      (fun t ht u hu => hKfinout t ht u (sphere_subset_collar hu))
  have hKσE : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ cellSet σ, x ∈ cellUnion S →
      Km t (D.chart x) = HE t x := by
    intro t ht x hx hxE
    have hbd := bd_of_mem_cellUnion hI.initial hσ hσS hxE
    have hS1 : D.chart x ∈ sphere (0 : CubeSp (dims σ)) 1 :=
      mem_sphere_zero_iff_norm.2 ((D.norm_chart_eq_one_iff hx).2 hbd)
    rw [hKmS t ht _ hS1, D.chart'_chart hx]
  -- the orbit of `σ`
  have hinv : ∀ (π : Equiv.Perm (Fin r)) {x : Fin r → Fin (N + 1) → ℝ},
      x ∈ cellSet (tupAct π σ) → tupAct π⁻¹ x ∈ cellSet σ := by
    intro π x hx
    have := (tupAct_mem_cellSet_iff π⁻¹ (σ := tupAct π σ)).2 hx
    rwa [tupAct_inv_tupAct] at this
  let H' : ℝ → (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ := fun t x =>
    if x ∈ cellUnion S then HE t x else
      if h : ∃ π : Equiv.Perm (Fin r), x ∈ cellSet (tupAct π σ) then
        tupAct h.choose (Km t (D.chart (tupAct h.choose⁻¹ x))) else 0
  have hH'E : ∀ t, ∀ x ∈ cellUnion S, H' t x = HE t x := fun t x hx => by
    simp only [H', hx, ↓reduceIte]
  have hH'π : ∀ t ∈ Icc (0 : ℝ) 1, ∀ π : Equiv.Perm (Fin r), ∀ x ∈ cellSet (tupAct π σ),
      H' t x = tupAct π (Km t (D.chart (tupAct π⁻¹ x))) := by
    intro t ht π x hx
    by_cases hxE : x ∈ cellUnion S
    · rw [hH'E t x hxE]
      have hyE : tupAct π⁻¹ x ∈ cellUnion S := tupAct_mem_cellUnion hI.equiv π⁻¹ hxE
      rw [hKσE t ht _ (hinv π hx) hyE, ← hHEe t ht π _ hyE, tupAct_tupAct_inv]
    · have hex : ∃ π : Equiv.Perm (Fin r), x ∈ cellSet (tupAct π σ) := ⟨π, hx⟩
      simp only [H', hxE, hex, ↓reduceIte, ↓reduceDIte]
      have e : hex.choose = π := cellSet_tupAct_disjoint hσ hex.choose_spec hx
      rw [e]
  set S' := S ∪ Finset.univ.image fun π : Equiv.Perm (Fin r) => tupAct π σ
  have hE' : cellUnion S' = cellUnion S ∪ ⋃ π : Equiv.Perm (Fin r), cellSet (tupAct π σ) := by
    ext x
    simp only [cellUnion, S', Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      mem_iUnion, exists_prop, mem_union]
    constructor
    · rintro ⟨τ, hτ | ⟨π, rfl⟩, hx⟩
      · exact Or.inl ⟨τ, hτ, hx⟩
      · exact Or.inr ⟨π, hx⟩
    · rintro (⟨τ, hτ, hx⟩ | ⟨π, hx⟩)
      · exact ⟨τ, Or.inl hτ, hx⟩
      · exact ⟨_, Or.inr ⟨π, rfl⟩, hx⟩
  have hKσ : IsHtpy (fun t x => Km t (D.chart x)) (cellSet σ) (Ydel r d) :=
    hKm.comp_right D.continuousOn_chart D.chart_mapsTo
  have hpiece : ∀ π : Equiv.Perm (Fin r), IsHtpy H' (cellSet (tupAct π σ)) (Ydel r d) := by
    intro π
    have h1 := (hKσ.comp_right (continuous_tupAct π⁻¹).continuousOn fun x hx => hinv π hx).comp_left
      (continuous_tupAct π).continuousOn fun y hy => (tupAct_mem_Ydel_iff π).2 hy
    exact h1.congr fun t ht x hx => hH'π t ht π x hx
  have hH' : IsHtpy H' (cellUnion S') (Ydel r d) := by
    rw [hE']
    exact (hHE.congr fun t _ x hx => hH'E t x hx).union (IsHtpy.iUnion hpiece fun π =>
      isClosed_cellSet _) (isClosed_cellUnion S) (isClosed_iUnion_of_finite fun π => isClosed_cellSet _)
  refine ⟨ft 1, ⟨?_, ?_, ?_, ?_, H', hH', ?_, ?_, ?_⟩⟩
  · intro τ hτ
    rcases Finset.mem_union.1 hτ with hτ | hτ
    · exact hI.cells τ hτ
    · obtain ⟨π, -, rfl⟩ := Finset.mem_image.1 hτ
      exact (isPiCell_tupAct_iff π).2 hσ
  · intro τ hτ ρ
    rcases Finset.mem_union.1 hτ with hτ | hτ
    · exact Finset.mem_union_left _ (hI.equiv τ hτ ρ)
    · obtain ⟨π, -, rfl⟩ := Finset.mem_image.1 hτ
      refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨ρ * π, Finset.mem_univ _, ?_⟩)
      rw [tupAct_mul]
  · intro τ hτ ν hν hνS
    have hνS0 : ν ∉ S := fun h => hνS (Finset.mem_union_left _ h)
    rcases Finset.mem_union.1 hτ with hτ | hτ
    · exact hI.initial τ hτ ν hν hνS0
    · obtain ⟨π, -, rfl⟩ := Finset.mem_image.1 hτ
      rw [prodDim_tupAct]
      exact hmin ν hν hνS0
  · exact hftc.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx => ⟨hI1, hx⟩
  · intro x hx
    rw [hE'] at hx
    rcases hx with hx | hx
    · rw [hH'E 0 x hx]; simp [HE, hH0 x hx]
    · obtain ⟨π, hx⟩ := mem_iUnion.1 hx
      have hy := hinv π hx
      rw [hH'π 0 ⟨le_rfl, zero_le_one⟩ π x hx]
      simp only [Km, htpyConcat_zero]
      rw [hKA0 _ (D.chart_mapsTo hy), D.chart'_chart hy,
        ← hg.equivariant π (cellSet_subset_PiK hσ hy), tupAct_tupAct_inv]
  · intro x hx
    rw [hE'] at hx
    rcases hx with hx | hx
    · rw [hH'E 1 x hx]; simp [HE]
    · obtain ⟨π, hx⟩ := mem_iUnion.1 hx
      have hy := hinv π hx
      rw [hH'π 1 hI1 π x hx, hKm1 _ (D.chart_mapsTo hy), D.chart'_chart hy, ← fr_tupAct,
        tupAct_tupAct_inv]
  · intro t ht ρ x hx
    rw [hE'] at hx
    rcases hx with hx | hx
    · rw [hH'E t x hx, hH'E t _ (tupAct_mem_cellUnion hI.equiv ρ hx), hHEe t ht ρ x hx]
    · obtain ⟨π, hx⟩ := mem_iUnion.1 hx
      have hρx : tupAct ρ x ∈ cellSet (tupAct (ρ * π) σ) := by
        rw [tupAct_mul]; exact (tupAct_mem_cellSet_iff ρ).2 hx
      rw [hH'π t ht _ _ hρx, hH'π t ht π x hx, mul_inv_rev, tupAct_mul ρ π, tupAct_mul π⁻¹ ρ⁻¹,
        tupAct_inv_tupAct]

end TopComb.MW
