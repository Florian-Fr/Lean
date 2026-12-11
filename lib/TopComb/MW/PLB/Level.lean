module

public import TopComb.MW.PLB.Core
public import TopComb.MW.PLB.GenPos

@[expose] public section

/-!
# The generic level and the slicing transport

In the product chart (`F (last) x = (x, 0)` in `I^s × I^c = I^{s+c}`), `ldSol_of_level` reduces
local disjunction to sliced configurations:

* the spread margin `μ` of `F^r` on `∂N^×` gives a level `b` with `‖b‖ < μ/4` from
  `SlicingStmt`;
* the fixed sheet moves to `x ↦ (x, b)` through `x ↦ (x, t b)`, without boundary `r`-fold
  points; `ExtOff` follows (`ExtOff.of_htpy`) and the collar (`ldSol_of_collar`) undoes the move;
* the slicing homeomorphism `χ̂⁻¹` (which fixes the fibre over `b`) makes every moving sheet an
  exact product over `closedBall b δ`: a `SlicedConfig`, with `Z` in the open cube.
-/

noncomputable section

open Set Metric

namespace TopComb.MW.L4

open TopComb.MW.R2 (append split split_append append_split norm_split norm_append continuous_split continuous_append)

variable {q c : ℕ} {n : Fin (q + 1) → ℕ}

/-- The family with the fixed sheet at level `v`. -/
def famLevel (F : CubeFamily (q + 1) (n (Fin.last q) + c) n) (v : Fin c → ℝ) :
    CubeFamily (q + 1) (n (Fin.last q) + c) n :=
  fun i => Fin.lastCases (motive := fun i => (Fin (n i) → ℝ) → Fin (n (Fin.last q) + c) → ℝ)
    (fun x => append x v) (fun j => F j.castSucc) i

@[simp] theorem famLevel_last (F : CubeFamily (q + 1) (n (Fin.last q) + c) n) (v : Fin c → ℝ)
    (x : Fin (n (Fin.last q)) → ℝ) : famLevel F v (Fin.last q) x = append x v := by
  simp [famLevel]

@[simp] theorem famLevel_castSucc (F : CubeFamily (q + 1) (n (Fin.last q) + c) n)
    (v : Fin c → ℝ) (j : Fin q) : famLevel F v j.castSucc = F j.castSucc := by
  simp [famLevel]

theorem isProperFamily_famLevel {F : CubeFamily (q + 1) (n (Fin.last q) + c) n}
    (hF : IsProperFamily F) {v : Fin c → ℝ} (hv : ‖v‖ < 1) : IsProperFamily (famLevel F v) := by
  intro i
  induction i using Fin.lastCases with
  | last =>
    refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
    · have : famLevel F v (Fin.last q) = fun x => append x v := funext fun x => famLevel_last F v x
      rw [this]
      exact (continuous_append.comp (continuous_id.prodMk continuous_const)).continuousOn
    · rw [famLevel_last]; exact append_mem_cube (mem_closedBall_zero_iff.1 hx) hv.le
    · rw [famLevel_last, mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, norm_append]
      constructor
      · intro h
        rcases le_total ‖x‖ ‖v‖ with h' | h'
        · rw [max_eq_right h'] at h; linarith
        · rwa [max_eq_left h'] at h
      · intro h; rw [h]; exact max_eq_left hv.le
  | cast j => rw [famLevel_castSucc]; exact hF j.castSucc

theorem tup_famLevel_sub {F : CubeFamily (q + 1) (n (Fin.last q) + c) n}
    (hlast : ∀ x ∈ Cube (n (Fin.last q)), F (Fin.last q) x = append x 0) {v : Fin c → ℝ}
    {x : CubeSp n} (hx : x ∈ CubeProd n) : ‖tup (famLevel F v) x - tup F x‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  induction i using Fin.lastCases with
  | last =>
    simp only [Pi.sub_apply, tup, famLevel_last]
    rw [hlast _ (mem_cube_of_mem_cubeProd hx _), ← TopComb.MW.R2.append_sub, sub_self, sub_zero,
      norm_append, norm_zero, max_eq_right (norm_nonneg _)]
  | cast j => simp [tup]

/-- **Generic level.** -/
theorem ldSol_of_level (hSl : SlicingStmt) (F : CubeFamily (q + 1) (n (Fin.last q) + c) n)
    (hF : IsProperFamily F) (hpl : ∀ i, TauCeti.IsPiecewiseAffineOn (F i) (Cube (n i)))
    (hinj : ∀ i, InjOn (F i) (Cube (n i))) (hq₀ : 1 ≤ q)
    (hlast : ∀ x ∈ Cube (n (Fin.last q)), F (Fin.last q) x = append x 0) (hE : ExtOff F)
    (hgp : SheetsGP n (n (Fin.last q) + c) F)
    (core : ∀ S : SlicedConfig q (n (Fin.last q)) c (fun j => n j.castSucc),
      (∀ x ∈ S.Z, x ∈ ball 0 1) → ExtOff (famOf S) →
        SheetsGP (fun j => n j.castSucc) (n (Fin.last q) + c) S.F →
        LDSol (FamilyClass.all (q + 1) (n (Fin.last q) + c)) (famOf S)) :
    LDSol (FamilyClass.all (q + 1) (n (Fin.last q) + c)) F := by
  have hbd : MapsTo (tup F) (CubeProdBd n) (OffDiag (q + 1) ((n (Fin.last q)) + c) (Cube ((n (Fin.last q)) + c))) := by
    obtain ⟨G, -, hGm, hGb⟩ := hE
    exact fun x hx => by rw [← hGb hx]; exact hGm (sphere_subset_closedBall hx)
  obtain ⟨μ, hμ, hμm⟩ := exists_spread_margin hF hbd
  -- the moving sheets in `I^(n (Fin.last q)) × I^c`
  set σ : Fin q → Set ((Fin (n (Fin.last q)) → ℝ) × (Fin c → ℝ)) := fun j =>
    (fun x => split (F j.castSucc x)) '' Cube (n j.castSucc)
  have hσ : ∀ j, IsCompactPolyhedron (σ j) := fun j =>
    (isCompactPolyhedron_cube _).image ((isPL_split univ).comp (hpl j.castSucc)
      (mapsTo_univ _ _)).isPLOn
  obtain ⟨b, hb, δ, hδ, hball, χ, χ', hχpl, hχ'pl, hχm, hχ'm, hχl, hχr, hχbd, hχfib, hχb, hχv⟩ :=
    hSl (n (Fin.last q)) c q σ hσ (μ / 4) (by linarith)
  have hb1 : ‖b‖ < 1 := mem_ball_zero_iff.1 (hball (mem_closedBall_self hδ.le))
  -- moving the fixed sheet to level `b`
  set β : ℝ → CubeFamily (q + 1) ((n (Fin.last q)) + c) n := fun t => famLevel F (t • b)
  have htb : ∀ t ∈ Icc (0 : ℝ) 1, ‖t • b‖ ≤ ‖b‖ := fun t ht => by
    rw [norm_smul, Real.norm_of_nonneg ht.1]; nlinarith [norm_nonneg b, ht.2]
  have hβp : ∀ t ∈ Icc (0 : ℝ) 1, IsProperFamily (β t) := fun t ht =>
    isProperFamily_famLevel hF (lt_of_le_of_lt (htb t ht) hb1)
  have hβfree : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ CubeProdBd n,
      tup (β t) x ∈ OffDiag (q + 1) ((n (Fin.last q)) + c) (Cube ((n (Fin.last q)) + c)) := fun t ht x hx => by
    refine ⟨fun i => (hβp t ht i).2.1 (mem_cube_of_mem_cubeProd (sphere_subset_closedBall hx) i),
      spread_pos_iff.1 ?_⟩
    have h1 := hμm x hx
    have h2 := spread_sub_le (tup F x) (tup (β t) x)
    have h3 : ‖tup F x - tup (β t) x‖ ≤ ‖t • b‖ := by
      rw [norm_sub_rev]; exact tup_famLevel_sub hlast (sphere_subset_closedBall hx)
    linarith [htb t ht]
  have hβ0 : ∀ i, ∀ x ∈ Cube (n i), β 0 i x = F i x := by
    intro i
    induction i using Fin.lastCases with
    | last => intro x hx; simp only [β, zero_smul, famLevel_last]; rw [hlast x hx]
    | cast j => intro x _; simp [β]
  have hcontβ : ∀ i, ContinuousOn (fun p : ℝ × (Fin (n i) → ℝ) => β p.1 i p.2)
      (Icc 0 1 ×ˢ Cube (n i)) := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      simp only [β, famLevel_last]
      exact (continuous_append.comp (continuous_snd.prodMk
        (continuous_fst.smul continuous_const))).continuousOn
    | cast j =>
      simp only [β, famLevel_castSucc]
      exact (hF j.castSucc).1.comp continuous_snd.continuousOn fun p hp => hp.2
  have hHt : IsHtpy (fun t => tup (β t)) (CubeProdBd n) (OffDiag (q + 1) ((n (Fin.last q)) + c) (Cube ((n (Fin.last q)) + c))) :=
    ⟨continuousOn_pi.2 fun i => (hcontβ i).comp (continuous_fst.prodMk
      ((continuous_apply i).comp continuous_snd)).continuousOn
        fun (p : ℝ × CubeSp n) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ CubeProdBd n) =>
        ⟨hp.1, mem_cube_of_mem_cubeProd (sphere_subset_closedBall hp.2) i⟩,
      fun t ht x hx => hβfree t ht x hx⟩
  set F3 := β 1
  have hE3 : ExtOff F3 := ExtOff.of_htpy β hHt (fun x hx => by
    funext i; exact hβ0 i _ (mem_cube_of_mem_cubeProd (sphere_subset_closedBall hx) i))
    (fun _ _ => rfl) hE
  have hF3 : IsProperFamily F3 := hβp 1 ⟨zero_le_one, le_rfl⟩
  -- the collar undoes the move
  refine ldSol_of_collar (β := β) ⟨fun i => (hcontβ i).mono (prod_mono subset_rfl
    sphere_subset_closedBall), fun t ht i x hx => ((hβp t ht i).2.2 x
      (sphere_subset_closedBall hx)).2 hx, fun i x hx => hβ0 i x (sphere_subset_closedBall hx),
    fun i x _ => rfl, fun t ht x hx => ?_⟩ ?_
  · have hx' : x ∈ CubeProdBd n := mem_cubeProdBd_of (fun i => sphere_subset_closedBall (hx i))
      (hx (Fin.last q))
    exact (hβfree t ht x hx').2
  -- the slicing transport `χ̂⁻¹`
  set eX : CubeIso ((n (Fin.last q)) + c) ((n (Fin.last q)) + c) :=
    ⟨fun y => append (χ' (split y)).1 (χ' (split y)).2,
      fun y => append (χ (split y)).1 (χ (split y)).2,
      continuous_append.comp_continuousOn (hχ'pl.continuousOn.comp continuous_split.continuousOn
        fun y hy => mem_closedBall_zero_iff.2 (by rw [norm_split]; exact mem_closedBall_zero_iff.1 hy)),
      continuous_append.comp_continuousOn (hχpl.continuousOn.comp continuous_split.continuousOn
        fun y hy => mem_closedBall_zero_iff.2 (by rw [norm_split]; exact mem_closedBall_zero_iff.1 hy)),
      fun y hy => by
        have := hχ'm (mem_closedBall_zero_iff.2 (by rw [norm_split]; exact mem_closedBall_zero_iff.1 hy))
        rw [Cube, mem_closedBall_zero_iff, norm_append_pair]; exact mem_closedBall_zero_iff.1 this,
      fun y hy => by
        have := hχm (mem_closedBall_zero_iff.2 (by rw [norm_split]; exact mem_closedBall_zero_iff.1 hy))
        rw [Cube, mem_closedBall_zero_iff, norm_append_pair]; exact mem_closedBall_zero_iff.1 this,
      fun y hy => by
        simp only [split_append]
        rw [hχr (mem_closedBall_zero_iff.2 (by rw [norm_split]; exact mem_closedBall_zero_iff.1 hy))]
        exact append_split y,
      fun y hy => by
        simp only [split_append]
        rw [hχl (mem_closedBall_zero_iff.2 (by rw [norm_split]; exact mem_closedBall_zero_iff.1 hy))]
        exact append_split y,
      fun y hy => by
        have hy' : split y ∈ closedBall (0 : (Fin (n (Fin.last q)) → ℝ) × (Fin c → ℝ)) 1 :=
          mem_closedBall_zero_iff.2 (by rw [norm_split]; exact mem_closedBall_zero_iff.1 hy)
        rw [mem_sphere_zero_iff_norm, norm_append_pair, ← mem_sphere_zero_iff_norm,
          ← hχbd _ (hχ'm hy'), hχr hy']
        simp only [mem_sphere_zero_iff_norm, norm_split]⟩
  apply eX.ldSol_of_map hF3
  have hE4 : ExtOff (eX.map F3) := eX.extOff_map hE3
  -- the sliced configuration
  have hcb : ∀ {z : (Fin (n (Fin.last q)) → ℝ) × (Fin c → ℝ)}, z ∈ closedBall (0 : (Fin (n (Fin.last q)) → ℝ) × (Fin c → ℝ)) 1 →
      (z ∈ χ' '' (closedBall 0 1 ∩ ⋃ j, σ j) ↔ χ z ∈ ⋃ j, σ j) := fun {z} hz => by
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩; rw [hχr hy1]; exact hy2
    · intro h; exact ⟨χ z, ⟨hχm hz, h⟩, hχl hz⟩
  have hσc : ∀ j, σ j ⊆ closedBall (0 : (Fin (n (Fin.last q)) → ℝ) × (Fin c → ℝ)) 1 := by
    rintro j _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff, norm_split]; exact mem_closedBall_zero_iff.1 ((hF _).2.1 hx)
  have hχ'b : ∀ x : Fin (n (Fin.last q)) → ℝ, ‖x‖ ≤ 1 → χ' (x, b) = (x, b) := fun x hx => by
    have hxb : (x, b) ∈ closedBall (0 : (Fin (n (Fin.last q)) → ℝ) × (Fin c → ℝ)) 1 := by
      rw [mem_closedBall_zero_iff, Prod.norm_def]; exact max_le hx hb1.le
    have h := hχl hxb; rw [hχb x] at h; exact h
  have hσm : ∀ j : Fin q, ∀ x ∈ Cube (n j.castSucc),
      split (F j.castSucc x) ∈ closedBall (0 : (Fin (n (Fin.last q)) → ℝ) × (Fin c → ℝ)) 1 :=
    fun j x hx => hσc j ⟨x, hx, rfl⟩
  set S : SlicedConfig q (n (Fin.last q)) c (fun j => n j.castSucc) :=
    { F := fun j x => χ' (split (F j.castSucc x))
      b := b
      δ := δ
      δ_pos := hδ
      ball_sub := hball
      pl := fun j => hχ'pl.comp ((isPL_split univ).comp (hpl j.castSucc) (mapsTo_univ _ _))
        fun x hx => hσm j x hx
      inj := fun j x hx y hy e => hinj j.castSucc hx hy (by
        have := congrArg χ e
        rw [hχr (hσm j x hx), hχr (hσm j y hy)] at this
        rw [← append_split (F j.castSucc x), ← append_split (F j.castSucc y), this])
      proper := fun j => ⟨fun x hx => hχ'm (hσm j x hx), fun x hx => by
        have hz := hσm j x hx
        rw [← hχbd _ (hχ'm hz), hχr hz, mem_sphere_zero_iff_norm, norm_split,
          ← mem_sphere_zero_iff_norm]
        exact (hF j.castSucc).2.2 x hx⟩
      vert := fun j x hx u hu => by
        have hxu : (x, u) ∈ closedBall (0 : (Fin (n (Fin.last q)) → ℝ) × (Fin c → ℝ)) 1 := by
          rw [mem_closedBall_zero_iff, Prod.norm_def]
          exact max_le (mem_closedBall_zero_iff.1 hx)
            (le_of_lt (mem_ball_zero_iff.1 (hball hu)))
        have hxb : (x, b) ∈ closedBall (0 : (Fin (n (Fin.last q)) → ℝ) × (Fin c → ℝ)) 1 := by
          rw [mem_closedBall_zero_iff, Prod.norm_def]
          exact max_le (mem_closedBall_zero_iff.1 hx) hb1.le
        have key : ∀ z ∈ closedBall (0 : (Fin (n (Fin.last q)) → ℝ) × (Fin c → ℝ)) 1,
            (z ∈ (fun y => χ' (split (F j.castSucc y))) '' Cube (n j.castSucc) ↔ χ z ∈ σ j) := by
          intro z hz
          constructor
          · rintro ⟨y, hy, rfl⟩; rw [hχr (hσm j y hy)]; exact ⟨y, hy, rfl⟩
          · rintro ⟨y, hy, hy'⟩
            refine ⟨y, hy, ?_⟩
            have hy'' : split (F j.castSucc y) = χ z := hy'
            show χ' (split (F j.castSucc y)) = z
            rw [hy'', hχl hz]
        rw [key _ hxu, key _ hxb, hχb]
        exact hχv j x hx u hu }
  have hfam : ∀ i, ∀ x ∈ Cube (n i), famOf S i x = eX.map F3 i x := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      intro x hx
      simp only [famOf_last, CubeIso.map, eX, F3, β, one_smul, famLevel_last, split_append]
      rw [hχ'b x (mem_closedBall_zero_iff.1 hx)]
    | cast j =>
      intro x _
      simp only [famOf_castSucc, CubeIso.map, eX, F3, β, famLevel_castSucc]
      rfl
  have hfam' : ∀ i, EqOn (famOf S i) (eX.map F3 i) (sphere 0 1) := fun i x hx =>
    hfam i x (sphere_subset_closedBall hx)
  have hES : ExtOff (famOf S) := ExtOff.of_eqOn (eX.isProperFamily_map hF3)
    (isProperFamily_famOf S) hfam' hE4
  -- `Z` lies in the open cube
  have hZ : ∀ x ∈ S.Z, x ∈ ball 0 1 := by
    intro x hx
    rw [mem_Z_iff] at hx
    choose z hz hz' using hx
    have hx1 : ‖x‖ ≤ 1 := by
      rcases isEmpty_or_nonempty (Fin q) with he | hne
      · exact absurd (he.false ⟨0, by omega⟩) id
      · obtain ⟨j⟩ := hne
        have := (S.proper j).1 (hz j)
        rw [hz' j, mem_closedBall_zero_iff, Prod.norm_def] at this
        exact le_of_max_le_left this
    refine mem_ball_zero_iff.2 (lt_of_le_of_ne hx1 fun h1 => ?_)
    -- a boundary `r`-fold point
    have hzs : ∀ j, z j ∈ sphere (0 : Fin (n j.castSucc) → ℝ) 1 := fun j => by
      rw [← (S.proper j).2 _ (hz j), hz' j, mem_sphere_zero_iff_norm, Prod.norm_def, h1]
      exact max_eq_left hb1.le
    set y : CubeSp n := fun i => Fin.lastCases (motive := fun i => Fin (n i) → ℝ) x z i
    have hyl : y (Fin.last q) = x := by simp [y]
    have hyc : ∀ j, y j.castSucc = z j := fun j => by simp [y]
    have hyc' : ∀ i, y i ∈ Cube (n i) := by
      intro i
      induction i using Fin.lastCases with
      | last => rw [hyl]; exact mem_closedBall_zero_iff.2 hx1
      | cast j => rw [hyc]; exact hz j
    have hyb : y ∈ CubeProdBd n := mem_cubeProdBd_of hyc' (j := Fin.last q)
      (by rw [hyl]; exact mem_sphere_zero_iff_norm.2 h1)
    obtain ⟨G, -, hGm, hGb⟩ := hES
    obtain ⟨-, i, k, hik⟩ := hGm (sphere_subset_closedBall hyb)
    rw [hGb hyb] at hik
    apply hik
    have hall : ∀ i, tup (famOf S) y i = append x b := by
      intro i
      induction i using Fin.lastCases with
      | last => show famOf S (Fin.last q) (y (Fin.last q)) = _; rw [hyl, famOf_last]
      | cast j => show famOf S j.castSucc (y j.castSucc) = _; rw [hyc, famOf_castSucc, hz' j]
    rw [hall i, hall k]
  -- the sheets stay in general position through `χ̂⁻¹`
  have hgpS : SheetsGP (fun j => n j.castSucc) (n (Fin.last q) + c) S.F := by
    have hcb : ∀ y ∈ closedBall (0 : Fin (n (Fin.last q) + c) → ℝ) 1,
        split y ∈ closedBall (0 : (Fin (n (Fin.last q)) → ℝ) × (Fin c → ℝ)) 1 := fun y hy =>
      mem_closedBall_zero_iff.2 (by rw [norm_split]; exact mem_closedBall_zero_iff.1 hy)
    exact hgp.castSucc.image (fun j x hx => (hF j.castSucc).2.1 hx)
      (f := fun y => χ' (split y)) (hχ'pl.comp ((isPL_split univ).mono (subset_univ _)) hcb)
      (fun y hy y' hy' e => by
        have := congrArg χ e
        simp only at this
        rw [hχr (hcb y hy), hχr (hcb y' hy')] at this
        rw [← append_split y, ← append_split y', this])
      (fun z hz hzs => by
        have h1 := hcb z hz
        rw [← hχbd _ (hχ'm h1), hχr h1, mem_sphere_zero_iff_norm, norm_split,
          ← mem_sphere_zero_iff_norm]
        exact hzs)
  obtain ⟨S', hS', -, hS'b, hfree⟩ := core S hZ hES hgpS
  exact ⟨S', hS', trivial, fun i x hx => by rw [hS'b i hx, hfam' i hx], hfree⟩

end TopComb.MW.L4
