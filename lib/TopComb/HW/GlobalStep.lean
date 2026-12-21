module

public import TopComb.HW.GlobalMove
public import TopComb.HW.GlobalLocal
public import TopComb.MW.Global.StepMain

@[expose] public section

/-!
# The nondegenerate cell step

`TopComb.HW.HInv.stepND` is the cell step of the globalization (`TopComb.MW.HInv.step`) for a map
that is PL and injective on every face of `K`, with a new map that is again PL and injective on
every face ([Sk06, §8]): the local theorems are used in the embedded pairing, the faces through the
moved disks are carried along by an ambient PL move of the ball (`TopComb.HW.exists_move`), and
the completion ends at the moved map (`TopComb.HW.exists_completion_fin`). The proof is that of
`HInv.step` with these three changes.

* `TopComb.HW.sep_of_two`: for `r = 2`, when a local theorem is applied (`d ≤ p + q + 1`), the
  disks have positive dimension and no face of `K` contains both.
* `TopComb.HW.HInv.congr_space`: the invariant only depends on the values of the map on `|K|`.

## References

* [Sk06] A. Skopenkov, *Embedding and knotting of manifolds in Euclidean spaces*,
  arXiv:math/0604045, §8.
-/

noncomputable section

namespace TopComb.HW

open Set Metric TopComb TopComb.MW
open Finset (card)

variable {r N d : ℕ} {K : Cx N} {dd : Fin r → ℕ} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
  {σ : Fin r → Finset (Fin (N + 1))} {S : Finset (Fin r → Finset (Fin (N + 1)))}

/-- For `r = 2` and faces of at most `k + 1 ≤ d - 2` vertices: if `d ≤ p + q + 1` for the
dimensions of two disjoint faces `σ₀, σ₁`, both have positive dimension and no face contains
both. -/
theorem sep_of_two {σ : Fin 2 → Finset (Fin (N + 1))} {k : ℕ}
    (hK : ∀ τ ∈ K.faces, card τ ≤ k + 1) (hkd : k + 3 ≤ d) (hσK : ∀ i, σ i ∈ K.faces)
    (hσn : ∀ i, (σ i).Nonempty) (hdisj : ∀ i j, i ≠ j → Disjoint (σ i) (σ j))
    (hw : (2 - 1) * d ≤ ∑ i, dims σ i + 1) :
    (∀ i, 0 < dims σ i) ∧ ∀ i j, i ≠ j → ∀ τ ∈ K.faces, σ i ⊆ τ → ¬ σ j ⊆ τ := by
  rw [Fin.sum_univ_two] at hw
  have h0 := hK _ (hσK 0)
  have h1 := hK _ (hσK 1)
  have hn0 := Finset.card_pos.2 (hσn 0)
  have hn1 := Finset.card_pos.2 (hσn 1)
  unfold dims at hw ⊢
  have hcard : ∀ i j : Fin 2, i ≠ j → card (σ i) + card (σ j) = card (σ 0) + card (σ 1) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [add_comm]
  refine ⟨fun i => ?_, fun i j hij τ hτ hi hj => ?_⟩
  · fin_cases i <;> simp <;> omega
  · have hu := Finset.card_le_card (Finset.union_subset hi hj)
    rw [Finset.card_union_of_disjoint (hdisj i j hij), hcard i j hij] at hu
    have := hK τ hτ
    omega

/-- The invariant only depends on the values of the map on `|K|`. -/
theorem HInv.congr_space {g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ}
    {f' : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hI : HInv K dd g S f) (h : ∀ x ∈ K.space, f x = f' x) :
    HInv K dd g S f' := by
  obtain ⟨H, hH, hH0, hH1, hHe⟩ := hI.hom
  refine ⟨hI.cells, hI.equiv, hI.initial, hI.cont.congr fun x hx => (h x hx).symm, H, hH, hH0,
    fun x hx => ?_, hHe⟩
  obtain ⟨τ, hτS, hxτ⟩ := mem_iUnion₂.1 hx
  rw [hH1 x hx]
  funext i
  exact h _ (cellSet_subset_space (hI.cells τ hτS) hxτ i)

/-- **The nondegenerate cell step**: `TopComb.MW.HInv.step` in the embedded pairing, for a PL map
`f` injective on every face of `K` and Ball data with PL charts and a PL gauge. After the local
theorems (`exists_local_emb`), the faces containing the moved disks are carried along by the
ambient move (`exists_move`), and the completed homotopy ends at the moved map
(`exists_completion_fin`). The new map is PL and injective on every face of `K`. The cell step is
for `r = 2`, where no face of `K` contains two moved disks. -/
theorem HInv.stepND {k : ℕ} (ld : LocalDisjunctionEmbStmt r d k)
    (lr : LocalRealizationEmbStmt r d k) (hr2 : r = 2)
    (hk : (r + 1) * k + 3 ≤ r * d) (hkd : k + 3 ≤ d) (hK : ∀ τ ∈ K.faces, card τ ≤ k + 1)
    {g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ}
    (hg : IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) (hI : HInv K dd g S f)
    (hsgp : IsStrongGP K f) (hpl : IsPLOn K f) (hinj : ∀ τ ∈ K.faces, InjOn f (face τ))
    (hσ : IsPiCell K dd σ) (hσS : σ ∉ S) (hmono : Monotone (dims σ))
    (hmin : ∀ τ, IsPiCell K dd τ → τ ∉ S → prodDim σ ≤ prodDim τ) (D : BallData K f σ)
    (hh : TauCeti.IsPiecewiseAffineOn D.h D.β) (hh' : TauCeti.IsPiecewiseAffineOn D.h' (Cube d))
    {γ : (Fin d → ℝ) → ℝ} (hγ : TauCeti.IsPiecewiseAffineOn γ univ)
    (hβ : ∀ y, y ∈ D.β ↔ γ (y - D.q) ≤ 1) (hint : ∀ y, y ∈ interior D.β ↔ γ (y - D.q) < 1) :
    ∃ f₁, HInv K dd g (S ∪ Finset.univ.image fun π : Equiv.Perm (Fin r) => tupAct π σ) f₁ ∧
      IsPLOn K f₁ ∧ ∀ τ ∈ K.faces, InjOn f₁ (face τ) := by
  classical
  have hr : 2 ≤ r := hr2.ge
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
  obtain ⟨KA, hKA, hKA0, hKAS, hKAA, hKAh⟩ := TopComb.MW.exists_prep (U := CubeSp (dims σ)) D.ρ_pos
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
  obtain ⟨L, Q, hLc, hLp, hL0, hLb, hL1, hQ, hQ0, hQS, hQ1, hLe, hLw⟩ :=
    exists_local_emb D ld lr (fun i => by have := hK _ (hσK i); unfold dims; omega) hr hmono hW
      hcod
    (family_rFoldFree_of_lt D hr hσ hsgp) hfface (Ψ0 := KA 1)
    ((hKA.continuousOn_slice hI1).mono closedBall_half_subset) hKAh
    (fun u hu => hKAA u (sphere_half_subset_collar hu))
  -- the ambient move
  have hcase : (∀ i, EqOn (L 1 i) (D.family i) (Cube (dims σ i))) ∨
      ((∀ i, 0 < dims σ i) ∧ ∀ i j, i ≠ j → ∀ τ ∈ K.faces, σ i ⊆ τ → ¬ σ j ⊆ τ) := by
    by_cases hw1 : (r - 1) * d ≤ ∑ i, dims σ i + 1
    · refine Or.inr ?_
      subst hr2
      exact sep_of_two hK hkd hσK hσ.nonempty hdisj hw1
    · exact Or.inl (hLw hw1)
  obtain ⟨f₁, hf₁pl, hf₁inj, hf₁out, hf₁β, hf₁N⟩ := exists_move D hh hh' hγ hβ hint hpl hinj hσK
    hcod (L 1) (hLp 1 hI1) hLe (hLb 1 hI1) hcase
  -- completion
  obtain ⟨ft, hftc, hft0, hftout, hftβ, hftN, hft1⟩ := exists_completion_fin D hI.cont hσK hdisj L
    hLc (fun t ht i => (hLp t ht i).2.1) hL0 hLb hf₁pl.isPiecewiseAffineOn.continuousOn hf₁out
    hf₁β hf₁N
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
  have hKfinout : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ TopComb.MW.collar (CubeSp (dims σ)),
      Kfin t u = fr (ft t) (D.chart' u) := by
    intro t ht u hu
    simp only [Kfin]
    split_ifs with h
    · have hS : u ∈ sphere (0 : CubeSp (dims σ)) (1 / 2) :=
        mem_sphere_zero_iff_norm.2 (le_antisymm h hu.1)
      rw [hQS t ht u hS, hQft t ht u (sphere_subset_closedBall hS)]
    · rfl
  have hout : IsHtpy (fun t u => fr (ft t) (D.chart' u)) (TopComb.MW.collar (CubeSp (dims σ)))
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
      isClosed_cellSet _) (isClosed_cellUnion S)
      (isClosed_iUnion_of_finite fun π => isClosed_cellSet _)
  have hI' : HInv K dd g S' (ft 1) := by
    refine ⟨?_, ?_, ?_, ?_, H', hH', ?_, ?_, ?_⟩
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
  exact ⟨f₁, HInv.congr_space hI' hft1, hf₁pl, hf₁inj⟩

end TopComb.HW
