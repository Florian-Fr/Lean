module

public import TopComb.HW.Statement
public import TopComb.HW.GlobalStep
public import TopComb.HW.ReapproxND
public import TopComb.HW.ReapproxProof
public import TopComb.ColoredTverberg.GeneralPosition
public import TopComb.Embedding.MomentCurve

@[expose] public section

/-!
# The nondegenerate globalization

Step A of Weber's proof ([Sk06, §8]): a complex of dimension at most `n` (`3 ≤ n`,
`3n + 3 ≤ 2d`) with a `ℤ/2`-map `Π₂^{n,n}(K) → S(W₂^{⊕d})` has a nondegenerate almost embedding in
`ℝ^d`, a PL map injective on every face that maps disjoint faces to disjoint sets
(`TopComb.HW.nondegAE_of`, `TopComb.HW.NondegAEStmt`).

The proof is the induction of the library's globalization (`TopComb.MW.exists_fr_mem_Ydel`) with
the invariant `HInv` together with nondegeneracy:

* the start map is affine on `Δ_N` with vertices on the moment curve (`exists_start`), hence
  injective on every face;
* the cell step is the nondegenerate one (`TopComb.HW.HInv.stepND`), with the Ball Lemma with PL
  charts (`TopComb.HW.exists_ballData_pl`) and the embedded local theorems (`HW/LocalEmb.lean`);
* after each step the map is re-approximated by `TopComb.HW.ReapproxNDStmt` (an explicit
  hypothesis), and the invariant survives small perturbations (`HInv.exists_close`).

`TopComb.HW.nondegAE_of` takes the PWZ embedding step in the range `3q + 3 ≤ 2d`
(`TopComb.HW.PWZStdWRStmt`; `HW/PWZ.lean` proves it) and
`ReapproxNDStmt` as explicit hypotheses; `TopComb.HW.nondegAE` discharges the second
(`TopComb.HW.reapproxND`), so that only `PWZStdWRStmt` remains.

## References

* [Sk06] A. Skopenkov, *Embedding and knotting of manifolds in Euclidean spaces*,
  arXiv:math/0604045, §8.
-/

noncomputable section

namespace TopComb.HW

open Set Metric Topology TopComb TopComb.MW
open Finset (card)

variable {r N d : ℕ} {K : Cx N} {dd : Fin r → ℕ}

/-- **The invariant is open**: it survives every perturbation of `f` smaller than some `ε > 0`
(the proof of `TopComb.MW.HInv.reapprox`, for a given approximation). -/
theorem HInv.exists_close {g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ}
    {S : Finset (Fin r → Finset (Fin (N + 1)))} {f₁ : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hI : HInv K dd g S f₁) :
    ∃ ε > 0, ∀ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space →
      (∀ x ∈ K.space, ‖f x - f₁ x‖ < ε) → HInv K dd g S f := by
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
  refine ⟨m / 4, by linarith, fun f hf hfε => ?_⟩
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
    hf.comp (continuous_apply i).continuousOn fun x hx => hEsp x hx i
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
  refine ⟨hI.cells, hI.equiv, hI.initial, hf, htpyConcat H Hl,
    hH.concat hHl (fun x hx => by simp [Hl, hH1 x hx]) (isClosed_cellUnion S),
    fun x hx => by simp [hH0 x hx], fun x hx => by simp [Hl], fun t ht π x hx => ?_⟩
  refine htpyConcat_equiv (fun t ht x hx => hHe t ht π x hx) (fun s _ x _ => ?_) t ht x hx
  funext i
  simp [Hl, fr]

/-- **The start map**: the affine map with vertices on the stretched moment curve is PL and
injective on every face of a complex whose faces have at most `k + 1 ≤ d + 1` vertices. -/
theorem exists_start {k : ℕ} (hK : ∀ τ ∈ K.faces, card τ ≤ k + 1) (hkd : k ≤ d) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsPLOn K f ∧ ∀ τ ∈ K.faces, InjOn f (face τ) := by
  refine ⟨affMap (stretchedPts d (N + 1)), isPLOn_affMap K _, fun τ hτ x hx y hy hxy => ?_⟩
  have hxK : x ∈ K.space := K.face_subset_space hτ hx
  have hyK : y ∈ K.space := K.face_subset_space hτ hy
  have hS : (supp x ∪ supp y).card ≤ d + 1 :=
    (Finset.card_le_card (Finset.union_subset hx.2 hy.2)).trans (by have := hK τ hτ; omega)
  have := Embedding.momentCurveMap_eq_of_card_le K (x := ⟨x, hxK⟩) (y := ⟨y, hyK⟩) hS
    (congrArg (WithLp.toLp 2) hxy)
  exact congrArg Subtype.val this

/-- **The nondegenerate globalization** ([Sk17, Thm 4.1] with `E₀ = ∅`, `E₁ = Π` for `r = 2`,
keeping the map nondegenerate): from the embedded local theorems and `ReapproxNDStmt`, a complex of
dimension `≤ k ≤ d - 3` with `3k + 3 ≤ 2d` and an `𝔖₂`-map `Π → S(W₂^{⊕d})` has a PL map `f`,
injective on every face, whose `f²` misses the diagonal on `Π`. -/
theorem exists_nondeg_fr_mem_Ydel {k : ℕ} (ld : LocalDisjunctionEmbStmt r d k)
    (lr : LocalRealizationEmbStmt r d k) (hr2 : r = 2) (hRe : ReapproxNDStmt r d k)
    (hk : (r + 1) * k + 3 ≤ r * d) (hkd : k + 3 ≤ d)
    (hK : ∀ τ ∈ K.faces, card τ ≤ k + 1) (hdd : ∀ i, dd i ≤ d)
    {g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ}
    (hg : IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsPLOn K f ∧ (∀ τ ∈ K.faces, InjOn f (face τ)) ∧
      ∀ σ, IsPiCell K dd σ → MapsTo (fr f) (cellSet σ) (Ydel r d) := by
  classical
  have hr : 2 ≤ r := hr2.ge
  have hrange : (r + 1) * k ≤ r * d := by omega
  suffices h : ∀ n, ∀ S f, (piCells K dd \ S).card = n → HInv K dd g S f → IsPLOn K f →
      IsStrongGP K f → LocInjR r K f → (∀ τ ∈ K.faces, InjOn f (face τ)) →
      ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsPLOn K f ∧ (∀ τ ∈ K.faces, InjOn f (face τ)) ∧
        ∀ σ, IsPiCell K dd σ → MapsTo (fr f) (cellSet σ) (Ydel r d) by
    obtain ⟨f₀, hpl₀, hinj₀⟩ := exists_start (d := d) (k := k) hK (by omega)
    obtain ⟨f, hGP, hPL, hSGP, hLI, hinj, -⟩ :=
      hRe hr hrange N K dd hK hdd f₀ hpl₀ hinj₀ 1 one_pos
    refine h _ ∅ f rfl ⟨fun _ h => absurd h (Finset.notMem_empty _),
      fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _),
      hGP.2.1, fun _ _ => 0, ?_, ?_, ?_, ?_⟩ hPL hSGP hLI hinj
    · rw [cellUnion_empty]
      exact ⟨by simp, fun _ _ => mapsTo_empty _ _⟩
    all_goals intros; simp_all [cellUnion_empty]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S f hn hI hpl hsgp hli hinj
  obtain ⟨H, hH, hH0, hH1, hHe⟩ := hI.hom
  have hfE : MapsTo (fr f) (cellUnion S) (Ydel r d) := fun x hx => by
    rw [← hH1 x hx]; exact hH.mapsTo 1 ⟨zero_le_one, le_rfl⟩ hx
  by_cases hall : ∀ σ, IsPiCell K dd σ → σ ∈ S
  · exact ⟨f, hpl, hinj, fun σ hσ x hx => hfE (mem_iUnion₂.2 ⟨σ, hall σ hσ, hx⟩)⟩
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
  obtain ⟨D, hh, hh', γ, hγ, hβ, hint⟩ := exists_ballData_pl hK hr hk (by omega) hpl hsgp hσ.1
    hσ.2.1 (fun x hx hbd => hfE (mem_cellUnion_of_bd hσ hmin hx hbd)) (hli σ hσ.1 hσ.2.1)
  obtain ⟨f₁, hI₁, hpl₁, hinj₁⟩ := HInv.stepND ld lr hr2 hk hkd hK hg hI hsgp hpl hinj hσ hσS
    hmono hmin D hh hh' hγ hβ hint
  obtain ⟨ε, hε, hclose⟩ := HInv.exists_close hI₁
  obtain ⟨f', hGP', hpl', hsgp', hli', hinj', hf'ε⟩ :=
    hRe hr hrange N K dd hK hdd f₁ hpl₁ hinj₁ ε hε
  refine ih _ ?_ _ f' rfl (hclose f' hGP'.2.1 hf'ε) hpl' hsgp' hli' hinj'
  rw [← hn]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, fun e => ?_⟩)
  · exact Finset.sdiff_subset_sdiff subset_rfl Finset.subset_union_left
  · have : σ ∈ piCells K dd \ (S ∪ Finset.univ.image fun π : Equiv.Perm (Fin r) => tupAct π σ) :=
      e ▸ hσmem
    exact (Finset.mem_sdiff.1 this).2 (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨1, Finset.mem_univ _, by simp⟩))

/-- **Nondegenerate almost embeddings** for `3 ≤ n` and `3n + 3 ≤ 2d`, from the PWZ
embedding step (in the range `3q + 3 ≤ 2d`) and re-approximation keeping
nondegeneracy, both explicit hypotheses. -/
theorem nondegAE_of (hPWZ : PWZStdWRStmt) {n d : ℕ} (hRe : ReapproxNDStmt 2 d n) (hn : 3 ≤ n)
    (hd : 3 * n + 3 ≤ 2 * d) : NondegAEStmt n d := by
  rintro N K hK ⟨g, hg⟩
  obtain ⟨f, hpl, hinj, hY⟩ := exists_nondeg_fr_mem_Ydel (r := 2) (dd := ![n, n])
    (localDisjunctionEmb hPWZ (k := n) (by omega)) (localRealizationEmb hPWZ (k := n) (by omega))
    rfl hRe (by omega) (by omega) hK
    (fun i => by fin_cases i <;> simp <;> omega) hg
  refine ⟨f, hpl, hinj, fun σ hσ τ hτ hστ => ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  have hcell : IsPiCell K ![n, n] ![σ, τ] := by
    refine ⟨fun i => by fin_cases i <;> simpa, fun i j hij => ?_, ⟨1, fun i => ?_⟩⟩
    · fin_cases i <;> fin_cases j <;> simp_all [hστ.symm]
    · fin_cases i
      · simpa using hK σ hσ
      · simpa using hK τ hτ
  obtain ⟨i, j, hij⟩ := hY _ hcell (x := ![x, y]) fun i => by fin_cases i <;> simpa
  fin_cases i <;> fin_cases j <;> simp_all [fr]

/-- **Nondegenerate almost embeddings** for `3 ≤ n` and `3n + 3 ≤ 2d`, from the PWZ
embedding step in the range `3q + 3 ≤ 2d` (`HW/PWZ.lean` proves it). -/
theorem nondegAE (hPWZ : PWZStdWRStmt) {n d : ℕ} (hn : 3 ≤ n) (hd : 3 * n + 3 ≤ 2 * d) :
    NondegAEStmt n d :=
  nondegAE_of hPWZ (reapproxND 2 d n) hn hd

end TopComb.HW
