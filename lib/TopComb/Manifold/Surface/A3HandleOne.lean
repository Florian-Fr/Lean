module

public import TopComb.Manifold.Surface.A3OneBdry

/-!
# Attaching a `1`-handle to a modelled space

Half A3 of the normal form of closed surfaces (track SF of Theorem 1.7(b) of arXiv:2107.09816).
The four corners of the attaching region are made vertices, the first attaching arc is
normalized on its boundary cycle (`Bdry.normalize_arc`), and the second arc lies either on
another cycle (normalized as well) or on the same cycle, in the complement of the first arc,
traversed in the same or in the opposite direction. In each case `exists_model_glueOne` with
the boundary cycles `bdryOfArcsA`, `…B`, `…C` gives a model of the attached space
(`exists_model_one`).
-/

@[expose] public section

open Set Topology Function Real CategoryTheory Limits

noncomputable section

universe u

namespace TopComb.Surface

/-! ### Lists -/

theorem list_split3 {α : Type*} (L : List α) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    L = L.take a ++ (L.drop a).take (b - a) ++ (L.drop b).take (c - b) ++ L.drop c := by
  have e1 : L.drop a = (L.drop a).take (b - a) ++ L.drop b := by
    conv_lhs => rw [← List.take_append_drop (b - a) (L.drop a)]
    rw [List.drop_drop, Nat.add_sub_cancel' hab]
  have e2 : L.drop b = (L.drop b).take (c - b) ++ L.drop c := by
    conv_lhs => rw [← List.take_append_drop (c - b) (L.drop b)]
    rw [List.drop_drop, Nat.add_sub_cancel' hbc]
  conv_lhs => rw [← List.take_append_drop a L, e1, e2]
  simp only [List.append_assoc]

namespace PolyComplex

variable {C : PolyComplex}

namespace Bdry

variable (B : C.Bdry)

/-- A vertex on the curve of a cycle sits at a multiple of `1 / n`. -/
theorem vertex_pos {L : List C.OEdge} (hL : L ∈ B.cyc) {t : ℝ}
    (h : B.IsStart (C.curve L (B.ne_nil L hL) t)) :
    ∃ k < L.length, ∃ M : ℤ, t = k / L.length + M := by
  obtain ⟨N, hN, x, hx, hxs⟩ := h
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  rw [B.startPt_eq_curve hN hk] at hxs
  obtain ⟨rfl, M, hM⟩ := B.curve_eq_curve hL hN hxs.symm
  exact ⟨k, hk, M, hM⟩

/-- The value of a curve at `(k + τ) / n`. -/
theorem curve_at {L : List C.OEdge} (hL : L ∈ B.cyc) {k : ℕ} (hk : k < L.length) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    C.curve L (B.ne_nil L hL) ((k + τ) / L.length) = C.opt L[k] τ := by
  have := C.curve_eq (B.ne_nil L hL) (B.link L hL) hk hτ 0
  rwa [Int.cast_zero, add_zero] at this

theorem nodup_fst_cons {L : List C.OEdge} {rest : List (List C.OEdge)}
    (hcyc : B.cyc = L :: rest) : (L.map Prod.fst).Nodup := by
  have := B.nodup_edge
  rw [hcyc, List.flatten_cons, List.map_append] at this
  exact (List.nodup_append.1 this).1

theorem nodup_fst_cons_cons {L L' : List C.OEdge} {rest : List (List C.OEdge)}
    (hcyc : B.cyc = L :: L' :: rest) : ((L ++ L').map Prod.fst).Nodup := by
  have := B.nodup_edge
  rw [hcyc, List.flatten_cons, List.flatten_cons, ← List.append_assoc, List.map_append] at this
  exact (List.nodup_append.1 this).1

end Bdry

end PolyComplex

/-! ### Lifts of an arc in a window -/

/-- A continuous function on `[-1, 1]` avoiding `[0, c] + ℤ` stays in one window `(c, 1) + k`. -/
theorem exists_window {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1)) {c : ℝ} (hc : 0 ≤ c)
    (havoid : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) c, ∀ k : ℤ, f y ≠ s + k) :
    ∃ k : ℤ, ∀ y ∈ Icc (-1 : ℝ) 1, f y - k ∈ Ioo c 1 := by
  have hp1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  set k := ⌊f 1⌋ with hk
  have h1 := Int.floor_le (f 1)
  have h2 := Int.lt_floor_add_one (f 1)
  have hu1 : f 1 - k ∈ Ioo c 1 := by
    refine ⟨?_, by linarith⟩
    by_contra hcon
    push Not at hcon
    exact havoid 1 hp1 (f 1 - k) ⟨by linarith, hcon⟩ k (by ring)
  refine ⟨k, fun y hy => ?_⟩
  have hsub : uIcc y 1 ⊆ Icc (-1 : ℝ) 1 := by
    rw [uIcc_of_le hy.2]; exact Icc_subset_Icc hy.1 le_rfl
  have hg : ContinuousOn (fun z => f z - k) (uIcc y 1) := (hf.mono hsub).sub continuousOn_const
  have ivt := intermediate_value_uIcc hg
  constructor
  · by_contra hcon
    push Not at hcon
    obtain ⟨z, hz, hz'⟩ := ivt (show c ∈ uIcc (f y - k) (f 1 - k) from
      mem_uIcc.2 (Or.inl ⟨hcon, hu1.1.le⟩))
    exact havoid z (hsub hz) c ⟨hc, le_rfl⟩ k (by simp only at hz'; linarith)
  · by_contra hcon
    push Not at hcon
    obtain ⟨z, hz, hz'⟩ := ivt (show (1 : ℝ) ∈ uIcc (f y - k) (f 1 - k) from
      mem_uIcc.2 (Or.inr ⟨hu1.2.le, hcon⟩))
    exact havoid z (hsub hz) 0 ⟨le_rfl, hc⟩ (k + 1) (by simp only at hz'; push_cast; linarith)

theorem abs_eq_one_of_end {ν : ℝ → ℝ} (hinj : InjOn ν (Icc (-1) 1)) {y : ℝ}
    (hy : y ∈ Icc (-1 : ℝ) 1) (h : ν y = ν (-1) ∨ ν y = ν 1) : |y| = 1 := by
  rcases h with h | h
  · rw [hinj hy ⟨le_rfl, by norm_num⟩ h]; norm_num
  · rw [hinj hy ⟨by norm_num, le_rfl⟩ h]; norm_num

theorem mem_Icc_of_strictMonoOn {ν : ℝ → ℝ} (hν : StrictMonoOn ν (Icc (-1) 1)) {y : ℝ}
    (hy : y ∈ Icc (-1 : ℝ) 1) : ν y ∈ Icc (ν (-1)) (ν 1) :=
  ⟨hν.monotoneOn ⟨le_rfl, by norm_num⟩ hy hy.1, hν.monotoneOn hy ⟨by norm_num, le_rfl⟩ hy.2⟩

theorem mem_Icc_of_strictAntiOn {ν : ℝ → ℝ} (hν : StrictAntiOn ν (Icc (-1) 1)) {y : ℝ}
    (hy : y ∈ Icc (-1 : ℝ) 1) : ν y ∈ Icc (ν 1) (ν (-1)) :=
  ⟨hν.antitoneOn hy ⟨by norm_num, le_rfl⟩ hy.2, hν.antitoneOn ⟨le_rfl, by norm_num⟩ hy hy.1⟩

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The first arc in normal form: the hypotheses of `exists_model_glueOne` for it. -/
theorem arc_one_facts {B₀ : Set X} (M : Model X B₀) (α : TopCat.of (TopCat.diskBoundary.{u} 1 ×
    TopCat.disk.{u} (2 - 1)) ⟶ TopCat.of X) (s : ℝ) (hs : |s| = 1) (σ : ℝ → ℝ)
    (hσ : ∀ y, σ (σ y) = y) (hσI : ∀ y ∈ Icc (-1 : ℝ) 1, σ y ∈ Icc (-1 : ℝ) 1)
    (hσabs : ∀ y, |σ y| = |y|)
    {L : List M.C.OEdge} (hL : L ∈ M.bd.cyc) {i q : ℕ} (hiq : i + q ≤ L.length)
    {ν : ℝ → ℝ} (hνinj : InjOn ν (Icc (-1) 1))
    (hνI : ∀ y ∈ Icc (-1 : ℝ) 1, ν y ∈ Icc ((i : ℝ) / L.length) (((i + q : ℕ) : ℝ) / L.length))
    (hνe : ∀ y ∈ Icc (-1 : ℝ) 1, ν y = i / L.length ∨ ν y = ((i + q : ℕ) : ℝ) / L.length →
      ν y = ν (-1) ∨ ν y = ν 1)
    (harc : ∀ y ∈ Icc (-1 : ℝ) 1, arc M.e α s hs (σ y) = M.C.curve L (M.bd.ne_nil L hL) (ν y))
    (A : List M.C.OEdge) (hA : ∀ k (hk : k < L.length), i ≤ k → k < i + q → ∃ x ∈ A, x.1 = L[k].1) :
    ∀ y ∈ Icc (-1 : ℝ) 1, ∀ f, M.C.IsEdge f → M.C.pair f = f → (∀ x ∈ A, x.1 ≠ f) →
      ∀ τ ∈ Icc (0 : ℝ) 1, arc M.e α s hs y = M.C.proj (M.C.point f τ) → |y| = 1 := by
  intro y hy f hf hfree hnot τ hτ h
  have hy' := hσI y hy
  rw [← hσ y, harc _ hy'] at h
  have hend := M.bd.eq_end_of_curve_eq hL hiq (hνI _ hy') hf hfree hτ h
    (fun k hk hik hkq hkf => by
      obtain ⟨x, hx, hxk⟩ := hA k hk hik hkq
      exact hnot x hx (hxk.trans hkf))
  have := abs_eq_one_of_end hνinj hy' (hνe _ hy' hend)
  rwa [hσabs] at this

theorem take_ne_nil' {α : Type*} {L : List α} {p : ℕ} (hp : 0 < p) (hpn : p < L.length) :
    L.take p ≠ [] := by
  intro h; have := congrArg List.length h
  rw [List.length_take, List.length_nil] at this; omega

theorem drop_ne_nil' {α : Type*} {L : List α} {p : ℕ} (hpn : p < L.length) : L.drop p ≠ [] := by
  intro h; have := congrArg List.length h
  rw [List.length_drop, List.length_nil] at this; omega

/-- **The `1`-handle on two different boundary cycles.** -/
theorem exists_model_one_caseA [T2Space Y] (B : Set X) (B' : Set Y)
    (α : TopCat.of (TopCat.diskBoundary.{u} 1 × TopCat.disk.{u} (2 - 1)) ⟶ TopCat.of X)
    (χ : TopCat.of (TopCat.disk.{u} 1 × TopCat.disk.{u} (2 - 1)) ⟶ TopCat.of Y)
    (j : TopCat.of X ⟶ TopCat.of Y)
    (sq : IsPushout α (TopCat.ofHom
      ((TopCat.diskBoundaryInclusion 1).hom.prodMap (ContinuousMap.id _))) j χ)
    (hαinj : Injective α)
    (hχB : ∀ w, χ w ∈ B' ↔ w.2 ∈ range (TopCat.diskBoundaryInclusion (2 - 1)))
    (hjB : ∀ x, x ∉ range α → (j x ∈ B' ↔ x ∈ B)) (M : Model X B)
    {L₀ L₁ : List M.C.OEdge} {rest : List (List M.C.OEdge)}
    (hcyc : M.bd.cyc = L₀ :: L₁ :: rest) (hL₀ : L₀ ∈ M.bd.cyc) (hL₁ : L₁ ∈ M.bd.cyc)
    {p q : ℕ} (hp : 0 < p) (hpn : p < L₀.length)
    (hq : 0 < q) (hqn : q < L₁.length) {lam lam₂ : ℝ → ℝ}
    (hc : ContinuousOn lam (Icc (-1) 1)) (hm : StrictMonoOn lam (Icc (-1) 1))
    (h0 : lam (-1) = 0) (h1 : lam 1 = p / L₀.length)
    (harc : ∀ y ∈ Icc (-1 : ℝ) 1, arc M.e α 1 (by norm_num) y =
      M.C.curve L₀ (M.bd.ne_nil L₀ hL₀) (lam y))
    (hc₂ : ContinuousOn lam₂ (Icc (-1) 1)) (hm₂ : StrictMonoOn lam₂ (Icc (-1) 1))
    (h0₂ : lam₂ (-1) = 0) (h1₂ : lam₂ 1 = q / L₁.length)
    (harc₂ : ∀ y ∈ Icc (-1 : ℝ) 1, arc M.e α (-1) (by norm_num) (-y) =
      M.C.curve L₁ (M.bd.ne_nil L₁ hL₁) (lam₂ y)) :
    Nonempty (Model Y B') := by
  have hn₀ : (0 : ℝ) < L₀.length := by exact_mod_cast (show 0 < L₀.length by omega)
  have hn₁ : (0 : ℝ) < L₁.length := by exact_mod_cast (show 0 < L₁.length by omega)
  have hA₁len : (L₀.take p).length = p := by simp; omega
  have hA₂len : (L₁.take q).length = q := by simp; omega
  have hfree : ∀ x ∈ L₀.take p ++ L₁.take q, M.C.IsEdge x.1 ∧ M.C.pair x.1 = x.1 := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact M.bd.free L₀ hL₀ x (List.mem_of_mem_take hx)
    · exact M.bd.free L₁ hL₁ x (List.mem_of_mem_take hx)
  have hnd : ((L₀.take p ++ L₁.take q).map Prod.fst).Nodup :=
    (M.bd.nodup_fst_cons_cons hcyc).sublist
      (List.Sublist.map Prod.fst ((List.take_sublist _ _).append (List.take_sublist _ _)))
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hp1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hnegI : ∀ y ∈ Icc (-1 : ℝ) 1, -y ∈ Icc (-1 : ℝ) 1 := fun y hy =>
    ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have S : SqData (L₀.take p).length (L₁.take q).length (fun y => L₀.length * lam y)
      (fun y => L₁.length * lam₂ (-y)) :=
    { hp := by omega
      hq := by omega
      ha := continuousOn_const.mul hc
      ham := fun a ha b hb hab => mul_lt_mul_of_pos_left (hm ha hb hab) hn₀
      ha0 := by simp [h0]
      ha1 := by simp only [h1, hA₁len]; field_simp
      hb := continuousOn_const.mul (hc₂.comp continuousOn_neg fun y hy => hnegI y hy)
      hba := fun a ha b hb hab => mul_lt_mul_of_pos_left (hm₂ (hnegI b hb) (hnegI a ha)
        (by linarith)) hn₁
      hb0 := by simp [h0₂]
      hb1 := by simp only [neg_neg, h1₂, hA₂len]; field_simp }
  refine exists_model_glueOne B B' α χ j sq hαinj hχB hjB M (L₀.take p) (L₁.take q) hfree hnd
    _ _ S ?_ ?_ ?_ ?_ (fun hinj => PolyComplex.GlueData.bdryOfArcsA _ _ hfree hnd M.bd
      (R₁ := L₀.drop p) (R₂ := L₁.drop q) (by rw [hcyc, List.take_append_drop,
        List.take_append_drop]) (take_ne_nil' hp hpn) (take_ne_nil' hq hqn) (drop_ne_nil' hpn)
      (drop_ne_nil' hqn) hinj)
  · intro y hy l hl τ hτ hay
    have hl' : l < L₀.length := by rw [hA₁len] at hl; omega
    rw [harc y hy, show lam y = (l + τ) / L₀.length by field_simp; linarith,
      M.bd.curve_at hL₀ hl' hτ, List.getElem_take]
  · intro y hy l hl τ hτ hby
    have hl' : l < L₁.length := by rw [hA₂len] at hl; omega
    have := harc₂ (-y) (hnegI y hy)
    rw [neg_neg] at this
    rw [this, show lam₂ (-y) = (l + τ) / L₁.length by field_simp; linarith,
      M.bd.curve_at hL₁ hl' hτ, List.getElem_take]
  · refine arc_one_facts M α 1 (by norm_num) id (fun _ => rfl) (fun y hy => hy) (fun _ => rfl)
      hL₀ (i := 0) (q := p) (by omega) hm.injOn ?_ ?_ (fun y hy => harc y hy) _ ?_
    · intro y hy
      have := mem_Icc_of_strictMonoOn hm hy
      rw [h0, h1] at this
      simpa using this
    · intro y hy h
      simp only [Nat.cast_zero, zero_div, zero_add] at h
      rcases h with h | h
      · left; rw [h, h0]
      · right; rw [h, h1]
    · intro k hk _ hkq
      exact ⟨L₀[k], List.mem_append_left _ (List.mem_take_iff_getElem.2 ⟨k, by simp; omega,
        rfl⟩), rfl⟩
  · refine arc_one_facts M α (-1) (by norm_num) (fun y => -y) (fun y => neg_neg y) hnegI
      (fun y => abs_neg y) hL₁ (i := 0) (q := q) (by omega) hm₂.injOn ?_ ?_
      (fun y hy => harc₂ y hy) _ ?_
    · intro y hy
      have := mem_Icc_of_strictMonoOn hm₂ hy
      rw [h0₂, h1₂] at this
      simpa using this
    · intro y hy h
      simp only [Nat.cast_zero, zero_div, zero_add] at h
      rcases h with h | h
      · left; rw [h, h0₂]
      · right; rw [h, h1₂]
    · intro k hk _ hkq
      exact ⟨L₁[k], List.mem_append_right _ (List.mem_take_iff_getElem.2 ⟨k, by simp; omega,
        rfl⟩), rfl⟩

/-- The first arc's facts, shared by the cases on one cycle. -/
theorem arc_first_facts {B₀ : Set X} (M : Model X B₀)
    (α : TopCat.of (TopCat.diskBoundary.{u} 1 × TopCat.disk.{u} (2 - 1)) ⟶ TopCat.of X)
    {L₀ : List M.C.OEdge} (hL₀ : L₀ ∈ M.bd.cyc) {p : ℕ} (hpn : p ≤ L₀.length)
    {lam : ℝ → ℝ} (hm : StrictMonoOn lam (Icc (-1) 1))
    (h0 : lam (-1) = 0) (h1 : lam 1 = p / L₀.length)
    (harc : ∀ y ∈ Icc (-1 : ℝ) 1, arc M.e α 1 (by norm_num) y =
      M.C.curve L₀ (M.bd.ne_nil L₀ hL₀) (lam y))
    (A : List M.C.OEdge) (hA : ∀ k (hk : k < L₀.length), k < p → L₀[k] ∈ A) :
    ∀ y ∈ Icc (-1 : ℝ) 1, ∀ f, M.C.IsEdge f → M.C.pair f = f → (∀ x ∈ A, x.1 ≠ f) →
      ∀ τ ∈ Icc (0 : ℝ) 1, arc M.e α 1 (by norm_num) y = M.C.proj (M.C.point f τ) →
        |y| = 1 := by
  refine arc_one_facts M α 1 (by norm_num) id (fun _ => rfl) (fun y hy => hy) (fun _ => rfl)
    hL₀ (i := 0) (q := p) (by omega) hm.injOn ?_ ?_ (fun y hy => harc y hy) A ?_
  · intro y hy
    have := mem_Icc_of_strictMonoOn hm hy
    rw [h0, h1] at this
    simpa using this
  · intro y hy h
    simp only [Nat.cast_zero, zero_div, zero_add] at h
    rcases h with h | h
    · left; rw [h, h0]
    · right; rw [h, h1]
  · intro k hk _ hkq
    exact ⟨L₀[k], hA k hk (by omega), rfl⟩

/-- **The `1`-handle on one boundary cycle, orientable.** -/
theorem exists_model_one_caseB [T2Space Y] (B : Set X) (B' : Set Y)
    (α : TopCat.of (TopCat.diskBoundary.{u} 1 × TopCat.disk.{u} (2 - 1)) ⟶ TopCat.of X)
    (χ : TopCat.of (TopCat.disk.{u} 1 × TopCat.disk.{u} (2 - 1)) ⟶ TopCat.of Y)
    (j : TopCat.of X ⟶ TopCat.of Y)
    (sq : IsPushout α (TopCat.ofHom
      ((TopCat.diskBoundaryInclusion 1).hom.prodMap (ContinuousMap.id _))) j χ)
    (hαinj : Injective α)
    (hχB : ∀ w, χ w ∈ B' ↔ w.2 ∈ range (TopCat.diskBoundaryInclusion (2 - 1)))
    (hjB : ∀ x, x ∉ range α → (j x ∈ B' ↔ x ∈ B)) (M : Model X B)
    {L₀ : List M.C.OEdge} {rest : List (List M.C.OEdge)}
    (hcyc : M.bd.cyc = L₀ :: rest) (hL₀ : L₀ ∈ M.bd.cyc)
    {p i q : ℕ} (hp : 0 < p) (hpi : p < i) (hq : 0 < q) (hiqn : i + q < L₀.length)
    {lam μ : ℝ → ℝ}
    (hc : ContinuousOn lam (Icc (-1) 1)) (hm : StrictMonoOn lam (Icc (-1) 1))
    (h0 : lam (-1) = 0) (h1 : lam 1 = p / L₀.length)
    (harc : ∀ y ∈ Icc (-1 : ℝ) 1, arc M.e α 1 (by norm_num) y =
      M.C.curve L₀ (M.bd.ne_nil L₀ hL₀) (lam y))
    (hcμ : ContinuousOn μ (Icc (-1) 1)) (hmμ : StrictAntiOn μ (Icc (-1) 1))
    (hμ1 : μ 1 = i / L₀.length) (hμ0 : μ (-1) = ((i + q : ℕ) : ℝ) / L₀.length)
    (harcμ : ∀ y ∈ Icc (-1 : ℝ) 1, arc M.e α (-1) (by norm_num) y =
      M.C.curve L₀ (M.bd.ne_nil L₀ hL₀) (μ y)) :
    Nonempty (Model Y B') := by
  set n := L₀.length with hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsplit := list_split3 L₀ (a := p) (b := i) (c := i + q) hpi.le (by omega)
  rw [Nat.add_sub_cancel_left] at hsplit
  set A₁ := L₀.take p
  set S := (L₀.drop p).take (i - p)
  set A₂ := (L₀.drop i).take q
  set T := L₀.drop (i + q)
  have hA₁len : A₁.length = p := by simp [A₁]; omega
  have hA₂len : A₂.length = q := by simp [A₂]; omega
  have hA₂get : ∀ l (hl : l < A₂.length), A₂[l] = L₀[i + l]'(by rw [hA₂len] at hl; omega) :=
    fun l hl => by simp [A₂, List.getElem_take, List.getElem_drop]
  have hfree : ∀ x ∈ A₁ ++ A₂, M.C.IsEdge x.1 ∧ M.C.pair x.1 = x.1 := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact M.bd.free L₀ hL₀ x (List.mem_of_mem_take hx)
    · exact M.bd.free L₀ hL₀ x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  have hnd : ((A₁ ++ A₂).map Prod.fst).Nodup := by
    have hsub : (A₁ ++ A₂).Sublist L₀ := by
      conv_rhs => rw [hsplit]
      simp only [List.append_assoc]
      exact (List.Sublist.refl A₁).append
        ((List.sublist_append_left A₂ T).trans (List.sublist_append_right S (A₂ ++ T)))
    exact (M.bd.nodup_fst_cons hcyc).sublist (List.Sublist.map Prod.fst hsub)
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hp1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have S' : SqData A₁.length A₂.length (fun y => n * lam y) (fun y => n * μ y - i) :=
    { hp := by omega
      hq := by omega
      ha := continuousOn_const.mul hc
      ham := fun a ha b hb hab => mul_lt_mul_of_pos_left (hm ha hb hab) hn'
      ha0 := by simp [h0]
      ha1 := by simp only [h1, hA₁len]; field_simp
      hb := (continuousOn_const.mul hcμ).sub continuousOn_const
      hba := fun a ha b hb hab => by
        have := mul_lt_mul_of_pos_left (hmμ ha hb hab) hn'
        simp only; linarith
      hb0 := by simp only [hμ1]; field_simp; ring
      hb1 := by simp only [hμ0, hA₂len]; field_simp; push_cast; ring }
  refine exists_model_glueOne B B' α χ j sq hαinj hχB hjB M A₁ A₂ hfree hnd
    _ _ S' ?_ ?_ ?_ ?_ (fun hinj => PolyComplex.GlueData.bdryOfArcsB _ _ hfree hnd M.bd
      (S := S) (T := T) (by rw [hcyc, ← hsplit]) (take_ne_nil' hp (by omega))
      (by rw [← List.length_pos_iff_ne_nil, hA₂len]; exact hq)
      (by intro h; have := congrArg List.length h; simp [S] at this; omega)
      (drop_ne_nil' hiqn) hinj)
  · intro y hy l hl τ hτ hay
    have hl' : l < n := by rw [hA₁len] at hl; omega
    rw [harc y hy, show lam y = (l + τ) / n by field_simp; linarith,
      M.bd.curve_at hL₀ hl' hτ, List.getElem_take]
  · intro y hy l hl τ hτ hby
    have hl' : i + l < n := by rw [hA₂len] at hl; omega
    rw [harcμ y hy, show μ y = ((i + l : ℕ) + τ) / n by push_cast; field_simp; linarith,
      M.bd.curve_at hL₀ hl' hτ, hA₂get]
  · exact arc_first_facts M α hL₀ (by omega) hm h0 h1 harc _ fun k hk hkp =>
      List.mem_append_left _ (List.mem_take_iff_getElem.2 ⟨k, by simp; omega, rfl⟩)
  · refine arc_one_facts M α (-1) (by norm_num) id (fun _ => rfl) (fun y hy => hy)
      (fun _ => rfl) hL₀ (i := i) (q := q) (by omega) hmμ.injOn ?_ ?_
      (fun y hy => harcμ y hy) _ ?_
    · intro y hy
      have := mem_Icc_of_strictAntiOn hmμ hy
      rw [hμ1, hμ0] at this
      exact this
    · intro y hy h
      rcases h with h | h
      · right; rw [h, hμ1]
      · left; rw [h, hμ0]
    · intro k hk hik hkq
      refine ⟨A₂[k - i]'(by rw [hA₂len]; omega), List.mem_append_right _ (List.getElem_mem _),
        ?_⟩
      rw [hA₂get]
      congr 2
      omega

/-- **The `1`-handle on one boundary cycle, twisted.** -/
theorem exists_model_one_caseC [T2Space Y] (B : Set X) (B' : Set Y)
    (α : TopCat.of (TopCat.diskBoundary.{u} 1 × TopCat.disk.{u} (2 - 1)) ⟶ TopCat.of X)
    (χ : TopCat.of (TopCat.disk.{u} 1 × TopCat.disk.{u} (2 - 1)) ⟶ TopCat.of Y)
    (j : TopCat.of X ⟶ TopCat.of Y)
    (sq : IsPushout α (TopCat.ofHom
      ((TopCat.diskBoundaryInclusion 1).hom.prodMap (ContinuousMap.id _))) j χ)
    (hαinj : Injective α)
    (hχB : ∀ w, χ w ∈ B' ↔ w.2 ∈ range (TopCat.diskBoundaryInclusion (2 - 1)))
    (hjB : ∀ x, x ∉ range α → (j x ∈ B' ↔ x ∈ B)) (M : Model X B)
    {L₀ : List M.C.OEdge} {rest : List (List M.C.OEdge)}
    (hcyc : M.bd.cyc = L₀ :: rest) (hL₀ : L₀ ∈ M.bd.cyc)
    {p i q : ℕ} (hp : 0 < p) (hpi : p < i) (hq : 0 < q) (hiqn : i + q < L₀.length)
    {lam μ : ℝ → ℝ}
    (hc : ContinuousOn lam (Icc (-1) 1)) (hm : StrictMonoOn lam (Icc (-1) 1))
    (h0 : lam (-1) = 0) (h1 : lam 1 = p / L₀.length)
    (harc : ∀ y ∈ Icc (-1 : ℝ) 1, arc M.e α 1 (by norm_num) y =
      M.C.curve L₀ (M.bd.ne_nil L₀ hL₀) (lam y))
    (hcμ : ContinuousOn μ (Icc (-1) 1)) (hmμ : StrictMonoOn μ (Icc (-1) 1))
    (hμ0 : μ (-1) = i / L₀.length) (hμ1 : μ 1 = ((i + q : ℕ) : ℝ) / L₀.length)
    (harcμ : ∀ y ∈ Icc (-1 : ℝ) 1, arc M.e α (-1) (by norm_num) y =
      M.C.curve L₀ (M.bd.ne_nil L₀ hL₀) (μ y)) :
    Nonempty (Model Y B') := by
  set n := L₀.length with hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsplit := list_split3 L₀ (a := p) (b := i) (c := i + q) hpi.le (by omega)
  rw [Nat.add_sub_cancel_left] at hsplit
  set A₁ := L₀.take p
  set S := (L₀.drop p).take (i - p)
  set Q := (L₀.drop i).take q
  set T := L₀.drop (i + q)
  set A₂ := M.C.revL Q with hA₂def
  have hA₁len : A₁.length = p := by simp [A₁]; omega
  have hQlen : Q.length = q := by simp [Q]; omega
  have hA₂len : A₂.length = q := by rw [hA₂def, M.C.length_revL, hQlen]
  have hQget : ∀ l (hl : l < Q.length), Q[l] = L₀[i + l]'(by rw [hQlen] at hl; omega) :=
    fun l hl => by simp [Q, List.getElem_take, List.getElem_drop]
  have hA₂get : ∀ l (hl : l < A₂.length),
      A₂[l] = M.C.revO (L₀[i + q - 1 - l]'(by rw [hA₂len] at hl; omega)) := fun l hl => by
    simp only [A₂, M.C.getElem_revL, hQlen]
    rw [hQget]
    congr 2
    omega
  have hQsub : ∀ x ∈ Q, x ∈ L₀ := fun x hx => List.mem_of_mem_drop (List.mem_of_mem_take hx)
  have hfree : ∀ x ∈ A₁ ++ A₂, M.C.IsEdge x.1 ∧ M.C.pair x.1 = x.1 := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact M.bd.free L₀ hL₀ x (List.mem_of_mem_take hx)
    · simp only [A₂, PolyComplex.revL, List.mem_map, List.mem_reverse] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact M.bd.free L₀ hL₀ y (hQsub y hy)
  have hnd : ((A₁ ++ A₂).map Prod.fst).Nodup := by
    have hsub : (A₁ ++ Q).Sublist L₀ := by
      conv_rhs => rw [hsplit]
      simp only [List.append_assoc]
      exact (List.Sublist.refl A₁).append
        ((List.sublist_append_left Q T).trans (List.sublist_append_right S (Q ++ T)))
    have h1 := (M.bd.nodup_fst_cons hcyc).sublist (List.Sublist.map Prod.fst hsub)
    rw [List.map_append, PolyComplex.map_fst_revL]
    rw [List.map_append] at h1
    exact ((List.reverse_perm _).append_left _).nodup_iff.2 h1
  have S' : SqData A₁.length A₂.length (fun y => n * lam y) (fun y => (i + q : ℕ) - n * μ y) :=
    { hp := by omega
      hq := by omega
      ha := continuousOn_const.mul hc
      ham := fun a ha b hb hab => mul_lt_mul_of_pos_left (hm ha hb hab) hn'
      ha0 := by simp [h0]
      ha1 := by simp only [h1, hA₁len]; field_simp
      hb := continuousOn_const.sub (continuousOn_const.mul hcμ)
      hba := fun a ha b hb hab => by
        have := mul_lt_mul_of_pos_left (hmμ ha hb hab) hn'
        simp only; linarith
      hb0 := by simp only [hμ1]; field_simp; ring
      hb1 := by simp only [hμ0, hA₂len]; field_simp; push_cast; ring }
  refine exists_model_glueOne B B' α χ j sq hαinj hχB hjB M A₁ A₂ hfree hnd
    _ _ S' ?_ ?_ ?_ ?_ (fun hinj => PolyComplex.GlueData.bdryOfArcsC _ _ hfree hnd M.bd
      (S := S) (Q := Q) (T := T) (by rw [hcyc, ← hsplit]) hA₂def (take_ne_nil' hp (by omega))
      (by intro h; have := congrArg List.length h; simp [S] at this; omega)
      (by rw [← List.length_pos_iff_ne_nil, hQlen]; exact hq)
      (drop_ne_nil' hiqn) hinj)
  · intro y hy l hl τ hτ hay
    have hl' : l < n := by rw [hA₁len] at hl; omega
    rw [harc y hy, show lam y = (l + τ) / n by field_simp; linarith,
      M.bd.curve_at hL₀ hl' hτ, List.getElem_take]
  · intro y hy l hl τ hτ hby
    have hl2 : l < q := by rw [hA₂len] at hl; exact hl
    have hl' : i + q - 1 - l < n := by omega
    have hτ' : 1 - τ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hcast : ((i + q - 1 - l : ℕ) : ℝ) = i + q - 1 - l := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [harcμ y hy, show μ y = ((i + q - 1 - l : ℕ) + (1 - τ)) / n by
      rw [hcast]; push_cast at hby; field_simp; linarith,
      M.bd.curve_at hL₀ hl' hτ', hA₂get, PolyComplex.opt_revO]
  · exact arc_first_facts M α hL₀ (by omega) hm h0 h1 harc _ fun k hk hkp =>
      List.mem_append_left _ (List.mem_take_iff_getElem.2 ⟨k, by simp; omega, rfl⟩)
  · refine arc_one_facts M α (-1) (by norm_num) id (fun _ => rfl) (fun y hy => hy)
      (fun _ => rfl) hL₀ (i := i) (q := q) (by omega) hmμ.injOn ?_ ?_
      (fun y hy => harcμ y hy) _ ?_
    · intro y hy
      have := mem_Icc_of_strictMonoOn hmμ hy
      rw [hμ0, hμ1] at this
      exact this
    · intro y hy h
      rcases h with h | h
      · left; rw [h, hμ0]
      · right; rw [h, hμ1]
    · intro k hk hik hkq
      have hkQ : L₀[k] ∈ Q := by
        rw [show L₀[k] = Q[k - i]'(by rw [hQlen]; omega) by rw [hQget]; congr 1; omega]
        exact List.getElem_mem _
      exact ⟨M.C.revO L₀[k], List.mem_append_right _
        (List.mem_map.2 ⟨_, List.mem_reverse.2 hkQ, rfl⟩), rfl⟩

/-- A vertex position in the window `(c, 1)`. -/
theorem vertex_in_window {n k : ℕ} {M : ℤ} {c t : ℝ} (hn : 0 < n) (hk : k < n)
    (hc : 0 ≤ c) (ht : t ∈ Ioo c 1) (h : t = k / n + M) : t = k / n ∧ c < k / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) ≤ k / n := div_nonneg (Nat.cast_nonneg k) hn'.le
  have hk1 : (k : ℝ) / n < 1 := by
    rw [div_lt_one hn']; exact_mod_cast hk
  have hM1 : (M : ℝ) < 1 := by linarith [ht.2]
  have hM2 : (-1 : ℝ) < M := by linarith [ht.1]
  have hM : M = 0 := by
    have a1 : M < (1 : ℤ) := by exact_mod_cast hM1
    have a2 : (-1 : ℤ) < M := by exact_mod_cast hM2
    omega
  rw [hM, Int.cast_zero, add_zero] at h
  exact ⟨h, h ▸ ht.1⟩

/-- **Attaching a `1`-handle to a modelled space.** -/
theorem exists_model_one [T2Space X] [T2Space Y] (B : Set X) (B' : Set Y)
    (α : TopCat.of (TopCat.diskBoundary.{u} 1 × TopCat.disk.{u} (2 - 1)) ⟶ TopCat.of X)
    (χ : TopCat.of (TopCat.disk.{u} 1 × TopCat.disk.{u} (2 - 1)) ⟶ TopCat.of Y)
    (j : TopCat.of X ⟶ TopCat.of Y)
    (sq : IsPushout α (TopCat.ofHom
      ((TopCat.diskBoundaryInclusion 1).hom.prodMap (ContinuousMap.id _))) j χ)
    (hαinj : Injective α) (hαB : ∀ s, α s ∈ B)
    (hχB : ∀ w, χ w ∈ B' ↔ w.2 ∈ range (TopCat.diskBoundaryInclusion (2 - 1)))
    (hjB : ∀ x, x ∉ range α → (j x ∈ B' ↔ x ∈ B)) (M : Model X B) :
    Nonempty (Model Y B') := by
  classical
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hp1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have h01 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- the corners become vertices
  obtain ⟨M₁, hM₁⟩ := exists_model_isStart M
    [α (bpt 1 (by norm_num), dmkc 1), α (bpt 1 (by norm_num), dmkc (-1)),
      α (bpt (-1) (by norm_num), dmkc 1), α (bpt (-1) (by norm_num), dmkc (-1))]
    (by simp [hαB])
  have : T2Space M₁.C.Space := M₁.e.symm.isEmbedding.t2Space
  set h₁ := arc M₁.e α 1 (by norm_num) with hh₁
  set h₂ := arc M₁.e α (-1) (by norm_num) with hh₂
  have hst : M₁.bd.IsStart (h₁ 1) ∧ M₁.bd.IsStart (h₁ (-1)) ∧ M₁.bd.IsStart (h₂ 1) ∧
      M₁.bd.IsStart (h₂ (-1)) :=
    ⟨hM₁ _ (by simp), hM₁ _ (by simp), hM₁ _ (by simp), hM₁ _ (by simp)⟩
  have hfb : ∀ (s : ℝ) (hs : |s| = 1) (y : ℝ), arc M₁.e α s hs y ∈ M₁.C.freeBoundary := by
    intro s hs y; rw [← M₁.he]; exact ⟨_, hαB _, rfl⟩
  have hconn : ∀ (s : ℝ) (hs : |s| = 1), IsPreconnected (arc M₁.e α s hs '' Icc (-1) 1) :=
    fun s hs => isPreconnected_Icc.image _ (continuous_arc _ _ _ _).continuousOn
  have hdisj : ∀ y y', h₁ y ≠ h₂ y' := fun y y' h =>
    bpt_ne (Prod.mk.inj (hαinj (M₁.e.injective h))).1
  -- the first arc
  obtain ⟨L, hL, t, ht⟩ := M₁.bd.exists_curve_of_mem_freeBoundary (hfb 1 (by norm_num) 0)
  have hsub₁ := M₁.bd.subset_range_curve (hconn 1 (by norm_num))
    (by rintro _ ⟨y, -, rfl⟩; exact hfb _ _ y) hL (by rw [← ht]; exact ⟨0, h01, rfl⟩)
  let B₁ := M₁.bd.ofPerm (List.perm_cons_erase hL)
  have hcyc₁ : B₁.cyc = L :: M₁.bd.cyc.erase L := rfl
  obtain ⟨B₂, L₀, hcyc₂, hL₀ne, p, lam, hst₂, hp, hpn, hc, hm, h0, h1, harc⟩ :=
    B₁.normalize_arc hcyc₁ (h := h₁) (continuous_arc _ _ _ _).continuousOn
      (injOn_arc _ _ hαinj _ _) hsub₁ ((M₁.bd.isStart_ofPerm _).2 hst.2.1)
      ((M₁.bd.isStart_ofPerm _).2 hst.1)
  have hst₂' : ∀ v, B₂.IsStart v ↔ M₁.bd.IsStart v := fun v =>
    (hst₂ v).trans (M₁.bd.isStart_ofPerm _)
  have hL₀ : L₀ ∈ B₂.cyc := by rw [hcyc₂]; exact List.mem_cons_self
  let M₂ : Model X B := ⟨M₁.C, M₁.e, M₁.he, M₁.two, B₂⟩
  -- the second arc
  obtain ⟨L', hL', t', ht'⟩ := B₂.exists_curve_of_mem_freeBoundary (hfb (-1) (by norm_num) 0)
  have hsub₂ := B₂.subset_range_curve (hconn (-1) (by norm_num))
    (by rintro _ ⟨y, -, rfl⟩; exact hfb _ _ y) hL' (by rw [← ht']; exact ⟨0, h01, rfl⟩)
  by_cases hLL : L' = L₀
  · -- both arcs on one cycle
    subst hLL
    obtain ⟨t₀, lam₂, hc₂, hmono, -, heq₂⟩ := exists_lift_of_range_subset
      (M₁.C.curve_add_one L' (B₂.ne_nil L' hL')) (M₁.C.continuous_curve _ (B₂.link L' hL'))
      (B₂.curve_injOn hL') (continuous_arc _ _ _ _).continuousOn (injOn_arc _ _ hαinj _ _) hsub₂
    set n := L'.length with hn
    have hn0 : 0 < n := by omega
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hpc : (0 : ℝ) ≤ p / n := div_nonneg (Nat.cast_nonneg p) hn'.le
    obtain ⟨k, hk⟩ := exists_window hc₂ hpc (by
      intro y hy s hs k h
      obtain ⟨y', hy', hy's⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hc
        (show s ∈ Icc (lam (-1)) (lam 1) by rw [h0, h1]; exact hs)
      apply hdisj y' y
      rw [harc y' hy', hh₂, heq₂ y hy, h, M₁.C.curve_add_int, hy's])
    set μ := fun y => lam₂ y - k with hμ
    have heqμ : ∀ y ∈ Icc (-1 : ℝ) 1, h₂ y = M₁.C.curve L' (B₂.ne_nil L' hL') (μ y) := by
      intro y hy
      rw [hh₂, heq₂ y hy, hμ]
      simp only
      conv_lhs => rw [show lam₂ y = (lam₂ y - k) + k by ring]
      rw [M₁.C.curve_add_int]
    have hvert : ∀ y ∈ Icc (-1 : ℝ) 1, M₁.bd.IsStart (h₂ y) →
        ∃ i < n, μ y = i / n ∧ p < i := by
      intro y hy hy'
      rw [← hst₂', heqμ y hy] at hy'
      obtain ⟨i, hi, M', hM'⟩ := B₂.vertex_pos hL' hy'
      obtain ⟨h1', h2'⟩ := vertex_in_window hn0 hi hpc (hk y hy) hM'
      refine ⟨i, hi, h1', ?_⟩
      have : (p : ℝ) < i := by
        rw [div_lt_div_iff_of_pos_right hn'] at h2'; exact h2'
      exact_mod_cast this
    obtain ⟨i₁, hi₁, hμ₁, hpi₁⟩ := hvert 1 hp1 hst.2.2.1
    obtain ⟨i₂, hi₂, hμ₂, hpi₂⟩ := hvert (-1) hm1 hst.2.2.2
    have hcμ : ContinuousOn μ (Icc (-1) 1) := hc₂.sub continuousOn_const
    have harc' : ∀ y ∈ Icc (-1 : ℝ) 1, arc M₂.e α 1 (by norm_num) y =
        M₂.C.curve L' (M₂.bd.ne_nil L' hL₀) (lam y) := harc
    rcases hmono with hmono | hanti
    · -- twisted
      have hmμ : StrictMonoOn μ (Icc (-1) 1) := fun a ha b hb hab => by
        simp only [hμ]; linarith [hmono ha hb hab]
      have hlt : i₂ < i₁ := by
        have := hmμ hm1 hp1 (by norm_num)
        rw [hμ₁, hμ₂, div_lt_div_iff_of_pos_right hn'] at this
        exact_mod_cast this
      exact exists_model_one_caseC B B' α χ j sq hαinj hχB hjB M₂ hcyc₂ hL₀ hp hpi₂
        (q := i₁ - i₂) (by omega) (by omega) hc hm h0 h1 harc' hcμ hmμ hμ₂
        (by rw [hμ₁, Nat.add_sub_cancel' hlt.le]) (fun y hy => heqμ y hy)
    · -- orientable
      have hmμ : StrictAntiOn μ (Icc (-1) 1) := fun a ha b hb hab => by
        simp only [hμ]; linarith [hanti ha hb hab]
      have hlt : i₁ < i₂ := by
        have := hmμ hm1 hp1 (by norm_num)
        rw [hμ₁, hμ₂, div_lt_div_iff_of_pos_right hn'] at this
        exact_mod_cast this
      exact exists_model_one_caseB B B' α χ j sq hαinj hχB hjB M₂ hcyc₂ hL₀ hp hpi₁
        (q := i₂ - i₁) (by omega) (by omega) hc hm h0 h1 harc' hcμ hmμ hμ₁
        (by rw [hμ₂, Nat.add_sub_cancel' hlt.le]) (fun y hy => heqμ y hy)
  · -- the arcs on two cycles
    have hL'r : L' ∈ M₁.bd.cyc.erase L := by
      rw [hcyc₂] at hL'
      rcases List.mem_cons.1 hL' with h | h
      · exact absurd h hLL
      · exact h
    have hperm : B₂.cyc.Perm (L' :: L₀ :: (M₁.bd.cyc.erase L).erase L') := by
      rw [hcyc₂]
      exact ((List.perm_cons_erase hL'r).cons L₀).trans (List.Perm.swap _ _ _)
    let B₃ := B₂.ofPerm hperm
    have hcyc₃ : B₃.cyc = L' :: L₀ :: (M₁.bd.cyc.erase L).erase L' := rfl
    have hnegI : ∀ y ∈ Icc (-1 : ℝ) 1, -y ∈ Icc (-1 : ℝ) 1 := fun y hy =>
      ⟨by linarith [hy.2], by linarith [hy.1]⟩
    obtain ⟨B₄, L₁, hcyc₄, hL₁ne, q, lam₂, -, hq, hqn, hc₂, hm₂, h0₂, h1₂, harc₂⟩ :=
      B₃.normalize_arc hcyc₃ (h := fun y => h₂ (-y))
        ((continuous_arc _ _ _ _).comp continuous_neg).continuousOn
        (fun y hy y' hy' hyy => neg_injective (injOn_arc _ _ hαinj _ _ (hnegI y hy)
          (hnegI y' hy') hyy))
        (by rintro _ ⟨y, hy, rfl⟩; exact hsub₂ ⟨-y, hnegI y hy, rfl⟩)
        ((B₂.isStart_ofPerm _).2 ((hst₂' _).2 (by simpa using hst.2.2.1)))
        ((B₂.isStart_ofPerm _).2 ((hst₂' _).2 (by simpa using hst.2.2.2)))
    let B₅ := B₄.ofPerm (show B₄.cyc.Perm (L₀ :: L₁ :: (M₁.bd.cyc.erase L).erase L') by
      rw [hcyc₄]; exact List.Perm.swap _ _ _)
    have hcyc₅ : B₅.cyc = L₀ :: L₁ :: (M₁.bd.cyc.erase L).erase L' := rfl
    let M₅ : Model X B := ⟨M₁.C, M₁.e, M₁.he, M₁.two, B₅⟩
    have hL₀₅ : L₀ ∈ M₅.bd.cyc := by rw [hcyc₅]; exact List.mem_cons_self
    have hL₁₅ : L₁ ∈ M₅.bd.cyc := by rw [hcyc₅]; exact List.mem_cons_of_mem _ List.mem_cons_self
    exact exists_model_one_caseA B B' α χ j sq hαinj hχB hjB M₅ hcyc₅ hL₀₅ hL₁₅ hp hpn hq hqn
      hc hm h0 h1 harc hc₂ hm₂ h0₂ h1₂ harc₂

end TopComb.Surface
