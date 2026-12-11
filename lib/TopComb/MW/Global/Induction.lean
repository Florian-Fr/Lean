module

public import TopComb.MW.Global.StepMain
public import TopComb.CoreLemma.Main
public import TopComb.PLApprox.Unconditional
public import TopComb.MW.Global.Ball.LocInj

@[expose] public section

/-!
# The induction over the orbits of cells of `Π`

[Sk17, Thm 4.1] with `E₀ = ∅`, `E₁ = Π`: starting from a PL map in strong general position
(`plApproxInput`, a theorem of 2612.02152) and `S = ∅`, add the `𝔖_r`-orbits of the cells of `Π` in
order of dimension (`HInv.step`), re-approximating the map by one in strong general position after
each step (`HInv.reapprox`). At the end `f^r` has no point on the diagonal over `Π`
(`exists_fr_mem_Ydel`).

The approximations are generic transverse interpolations (`plApprox_li`, from
`PLApprox.exists_transverse_interp` and `transverseInput` of 2612.02152): besides strong general
position they are injective near every `r`-fold point of a cell on its closed face (`LocInjR`, from
`PLApproxExt.exists_nhds_injOn_interp`), the local-injectivity hypothesis of the Ball Lemma.
-/

namespace TopComb.MW

open Set Metric Topology TopComb
open Finset (card)

variable {r N d : ℕ} {K : Cx N} {dd : Fin r → ℕ}

/-- **Local injectivity at `r`-fold points** (the hypothesis of the Ball Lemma that gives
injectivity on the disks, for every cell of pairwise disjoint faces): `f` is injective near every
`r`-fold point of a cell on the closed face. -/
def LocInjR (r : ℕ) (K : Cx N) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) : Prop :=
  ∀ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ K.faces) →
    (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ∀ x ∈ cellSet σ, (∀ i j, f (x i) = f (x j)) →
      ∀ i, ∃ U ∈ 𝓝 (x i), InjOn f (U ∩ face (σ i))

/-- **PL approximation with local injectivity**: `PLApproxInput` (general position and strong
general position) together with `LocInjR`, by generic transverse interpolations. -/
theorem plApprox_li {k : ℕ} (hr : 2 ≤ r) (hdd : ∀ i, dd i ≤ d) (hK : ∀ τ ∈ K.faces, card τ ≤ k + 1)
    (hrange : (r + 1) * k ≤ r * d) {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f K.space) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsGP K dd g ∧ IsPLOn K g ∧ IsStrongGP K g ∧
      LocInjR r K g ∧ ∀ x ∈ K.space, ‖g x - f x‖ < ε := by
  obtain ⟨m, hm, Y, hY, hYT, happrox⟩ :=
    PLApprox.exists_transverse_interp (r := r) (transverseInput d) (by omega) K hf hε
  refine ⟨PLApprox.interp m Y, PLApprox.isGP_interp hm hr hdd K hY, PLApprox.isPLOn_interp hm K Y,
    PLApprox.isStrongGP_interp hm hr K hY hYT, ?_, happrox⟩
  intro σ hσ hdisj x hx hcoin i
  refine PLApproxExt.exists_nhds_injOn_interp hm hr hY hYT (by omega) hK hrange hσ x
    ⟨hx, fun a b hab => ?_, hcoin⟩ i
  by_contra hne
  exact ne_of_mem_face_of_disjoint (hdisj a b hne) (hx a) (hx b) hab

/-- **Re-approximation**: the invariant survives a small perturbation of `f`, so `f` can be
replaced by a PL map in strong general position. -/
theorem HInv.reapprox {g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ}
    {S : Finset (Fin r → Finset (Fin (N + 1)))} {f₁ : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hI : HInv K dd g S f₁) (hr : 2 ≤ r) (hdd : ∀ i, dd i ≤ d) {k : ℕ}
    (hK : ∀ τ ∈ K.faces, card τ ≤ k + 1) (hrange : (r + 1) * k ≤ r * d) :
    ∃ f, HInv K dd g S f ∧ IsPLOn K f ∧ IsStrongGP K f ∧ LocInjR r K f := by
  classical
  obtain ⟨H, hH, hH0, hH1, hHe⟩ := hI.hom
  set E := cellUnion S
  have hEsp : ∀ x ∈ E, ∀ i, x i ∈ K.space := by
    intro x hx i
    obtain ⟨τ, hτS, hxτ⟩ := mem_iUnion₂.1 hx
    exact cellSet_subset_space (hI.cells τ hτS) hxτ i
  -- the separation function `ψ(y) = max_{i,j} ‖yᵢ - yⱼ‖`
  let ψ : (Fin r → Fin d → ℝ) → ℝ := fun y => ‖fun p : Fin r × Fin r => y p.1 - y p.2‖
  have hψc : Continuous ψ := by fun_prop
  have hψpos : ∀ y ∈ Ydel r d, 0 < ψ y := by
    rintro y ⟨i, j, hij⟩
    refine norm_pos_iff.2 fun h => hij ?_
    have := congrFun h (i, j)
    simpa [sub_eq_zero] using this
  have hfr : ContinuousOn (fr f₁) E := continuousOn_pi.2 fun i =>
    hI.cont.comp (continuous_apply i).continuousOn fun x hx => hEsp x hx i
  have hfrY : MapsTo (fr f₁) E (Ydel r d) := fun x hx => by
    rw [← hH1 x hx]; exact hH.mapsTo 1 ⟨zero_le_one, le_rfl⟩ hx
  -- a lower bound `m > 0` of `ψ ∘ f₁^r` on the compact set `E`
  obtain ⟨m, hm, hmE⟩ : ∃ m > 0, ∀ x ∈ E, m ≤ ψ (fr f₁ x) := by
    rcases (E).eq_empty_or_nonempty with hE | hE
    · exact ⟨1, one_pos, fun x hx => by rw [hE] at hx; exact absurd hx (Set.notMem_empty x)⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_cellUnion S).exists_isMinOn hE
        (hψc.comp_continuousOn hfr)
      exact ⟨ψ (fr f₁ x₀), hψpos _ (hfrY hx₀), fun x hx => hmin hx⟩
  obtain ⟨f, hfGP, hfpl, hfS, hfli, hfε⟩ :=
    plApprox_li (k := k) hr hdd hK hrange hI.cont (show 0 < m / 4 by linarith)
  have hψlip : ∀ y y' : Fin r → Fin d → ℝ, ψ y - ψ y' ≤ 2 * ‖y - y'‖ := by
    intro y y'
    have heq : (fun p : Fin r × Fin r => y p.1 - y p.2) = (fun p : Fin r × Fin r => y' p.1 - y' p.2)
        + (fun p : Fin r × Fin r => (y - y') p.1 - (y - y') p.2) := by
      funext p; simp only [Pi.add_apply, Pi.sub_apply]; abel
    have h1 : ψ y ≤ ψ y' + ‖fun p : Fin r × Fin r => (y - y') p.1 - (y - y') p.2‖ := by
      simp only [ψ]; rw [heq]; exact norm_add_le _ _
    have h2 : ‖fun p : Fin r × Fin r => (y - y') p.1 - (y - y') p.2‖ ≤ 2 * ‖y - y'‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => ?_
      calc ‖(y - y') p.1 - (y - y') p.2‖ ≤ ‖(y - y') p.1‖ + ‖(y - y') p.2‖ := norm_sub_le _ _
        _ ≤ ‖y - y'‖ + ‖y - y'‖ := add_le_add (norm_le_pi_norm _ _) (norm_le_pi_norm _ _)
        _ = 2 * ‖y - y'‖ := by ring
    linarith
  -- the straight line from `f₁^r` to `f^r`
  set Hl : ℝ → (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ :=
    fun s x => (1 - s) • fr f₁ x + s • fr f x
  have hfc : ContinuousOn (fr f) E := continuousOn_pi.2 fun i =>
    hfGP.2.1.comp (continuous_apply i).continuousOn fun x hx => hEsp x hx i
  have hHl : IsHtpy Hl E (Ydel r d) := by
    refine ⟨((continuous_const.sub continuous_fst).continuousOn.smul (hfr.comp
      continuous_snd.continuousOn mapsTo_prod_snd)).add (continuous_fst.continuousOn.smul
      (hfc.comp continuous_snd.continuousOn mapsTo_prod_snd)), fun s hs x hx => ?_⟩
    have hclose : ‖Hl s x - fr f₁ x‖ ≤ m / 4 := by
      have : Hl s x - fr f₁ x = s • (fr f x - fr f₁ x) := by
        simp only [Hl]; rw [smul_sub, sub_smul, one_smul]; abel
      rw [this, norm_smul, Real.norm_of_nonneg hs.1]
      have hd : ‖fr f x - fr f₁ x‖ ≤ m / 4 :=
        (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => (hfε _ (hEsp x hx i)).le
      nlinarith [norm_nonneg (fr f x - fr f₁ x), hs.2]
    have := hψlip (fr f₁ x) (Hl s x)
    rw [norm_sub_rev] at this
    have hψx := hmE x hx
    have hpos : 0 < ψ (Hl s x) := by linarith
    by_contra hY
    simp only [Ydel, Set.mem_ofPred_eq, not_exists, not_not] at hY
    have : ψ (Hl s x) = 0 := by
      simp only [ψ]
      rw [norm_eq_zero]
      funext p; simp [hY p.1 p.2]
    linarith
  refine ⟨f, ⟨hI.cells, hI.equiv, hI.initial, hfGP.2.1, htpyConcat H Hl,
    hH.concat hHl (fun x hx => by simp [Hl, hH1 x hx]) (isClosed_cellUnion S),
    fun x hx => by simp [hH0 x hx], fun x hx => by simp [Hl], fun t ht π x hx => ?_⟩,
    hfpl, hfS, hfli⟩
  refine htpyConcat_equiv (fun t ht x hx => hHe t ht π x hx) (fun s _ x _ => ?_) t ht x hx
  funext i
  simp [Hl, fr]

/-- The cells of `Π_r^{dd}(K)`. -/
noncomputable def piCells (K : Cx N) (dd : Fin r → ℕ) : Finset (Fin r → Finset (Fin (N + 1))) := by
  classical exact Finset.univ.filter (IsPiCell K dd)

theorem mem_piCells {σ : Fin r → Finset (Fin (N + 1))} : σ ∈ piCells K dd ↔ IsPiCell K dd σ := by
  classical
  simp [piCells]

theorem cellUnion_empty : cellUnion (∅ : Finset (Fin r → Finset (Fin (N + 1)))) = ∅ := by
  simp [cellUnion]

/-- **[Sk17, Thm 4.1] with `E₀ = ∅`, `E₁ = Π`**, from the interfaces: a complex of dimension
`≤ k ≤ d - 3` with an `𝔖_r`-map `Π → S(W_r^{⊕d})` has a map `f` whose `f^r` misses the diagonal on `Π`. -/
theorem exists_fr_mem_Ydel {Reg : FamilyClass r d} (hReg : Reg.HasPL)
    (ld : LocalDisjunctionStmt r d Reg) (lr : LocalRealizationStmt r d Reg)
    {k : ℕ} (ball : BallLemmaStmt r d k) (hr : 2 ≤ r) (hk : (r + 1) * k + 3 ≤ r * d)
    (hkd : k + 3 ≤ d)
    (hK : ∀ τ ∈ K.faces, card τ ≤ k + 1) (hdd : ∀ i, dd i ≤ d)
    {g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ}
    (hg : IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧
      ∀ σ, IsPiCell K dd σ → MapsTo (fr f) (cellSet σ) (Ydel r d) := by
  classical
  suffices h : ∀ n, ∀ S f, (piCells K dd \ S).card = n → HInv K dd g S f → IsPLOn K f →
      IsStrongGP K f → LocInjR r K f → ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ,
        ContinuousOn f K.space ∧ ∀ σ, IsPiCell K dd σ → MapsTo (fr f) (cellSet σ) (Ydel r d) by
    have hrange : (r + 1) * k ≤ r * d := by omega
    obtain ⟨f₀, hGP, hPL, hSGP, hLI, -⟩ :=
      plApprox_li (dd := dd) hr hdd hK hrange (f := fun _ => 0) continuousOn_const one_pos
    refine h _ ∅ f₀ rfl ⟨fun _ h => absurd h (Finset.notMem_empty _),
      fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _),
      hGP.2.1, fun _ _ => 0, ?_, ?_, ?_, ?_⟩ hPL hSGP hLI
    · rw [cellUnion_empty]
      exact ⟨by simp, fun _ _ => mapsTo_empty _ _⟩
    all_goals intros; simp_all [cellUnion_empty]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S f hn hI hpl hsgp hli
  obtain ⟨H, hH, hH0, hH1, hHe⟩ := hI.hom
  have hfE : MapsTo (fr f) (cellUnion S) (Ydel r d) := fun x hx => by
    rw [← hH1 x hx]; exact hH.mapsTo 1 ⟨zero_le_one, le_rfl⟩ hx
  by_cases hall : ∀ σ, IsPiCell K dd σ → σ ∈ S
  · exact ⟨f, hI.cont, fun σ hσ x hx => hfE (mem_iUnion₂.2 ⟨σ, hall σ hσ, hx⟩)⟩
  push Not at hall
  obtain ⟨σ₀, hσ₀, hσ₀S⟩ := hall
  have hne : (piCells K dd \ S).Nonempty :=
    ⟨σ₀, Finset.mem_sdiff.2 ⟨mem_piCells.2 hσ₀, hσ₀S⟩⟩
  obtain ⟨σ₁, hσ₁mem, hσ₁min⟩ := (piCells K dd \ S).exists_min_image prodDim hne
  obtain ⟨hσ₁c, hσ₁S⟩ := Finset.mem_sdiff.1 hσ₁mem
  -- sort the dimensions of the representative of the orbit
  set π₀ : Equiv.Perm (Fin r) := (Tuple.sort (dims σ₁)).symm
  set σ := tupAct π₀ σ₁
  have hσ : IsPiCell K dd σ := (isPiCell_tupAct_iff π₀).2 (mem_piCells.1 hσ₁c)
  have hσS : σ ∉ S := fun h => hσ₁S (by
    have := hI.equiv σ h π₀⁻¹
    rwa [tupAct_inv_tupAct] at this)
  have hmono : Monotone (dims σ) := by
    rw [dims_tupAct]
    intro i j hij
    simpa [π₀] using Tuple.monotone_sort (dims σ₁) hij
  have hmin : ∀ τ, IsPiCell K dd τ → τ ∉ S → prodDim σ ≤ prodDim τ := fun τ hτ hτS => by
    rw [prodDim_tupAct]
    exact hσ₁min τ (Finset.mem_sdiff.2 ⟨mem_piCells.2 hτ, hτS⟩)
  have hσmem : σ ∈ piCells K dd \ S := Finset.mem_sdiff.2 ⟨mem_piCells.2 hσ, hσS⟩
  obtain ⟨D⟩ := ball N K f hK hr hk hkd hpl hsgp σ hσ.1 hσ.2.1 (fun x hx hbd =>
    hfE (mem_cellUnion_of_bd hσ hmin hx hbd)) (hli σ hσ.1 hσ.2.1)
  obtain ⟨f₁, hI₁⟩ := hI.step hReg ld lr hr hk hkd hK hg hsgp hσ hσS hmono hmin D
  obtain ⟨f', hI', hpl', hsgp', hli'⟩ := hI₁.reapprox hr hdd hK (by omega)
  refine ih _ ?_ _ f' rfl hI' hpl' hsgp' hli'
  rw [← hn]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, fun e => ?_⟩)
  · exact Finset.sdiff_subset_sdiff subset_rfl Finset.subset_union_left
  · have : σ ∈ piCells K dd \ (S ∪ Finset.univ.image fun π : Equiv.Perm (Fin r) => tupAct π σ) :=
      e ▸ hσmem
    exact (Finset.mem_sdiff.1 this).2 (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨1, Finset.mem_univ _, by simp⟩))

end TopComb.MW
