module

public import AdmissiblePrescribable.PLTop.DisjBalls

@[expose] public section

/-!
# Thinness of the neighbourhoods of the disk (Thm 6.1)

Each property holds for all small neighbourhoods `U` of the disk, i.e. eventually along
`(𝓝ˢ disk).smallSets`; the proofs are by compactness. Typically a compact set `C` (such as the
image under `g` of the part of `|K|` outside a relatively open set) misses the compact disk, and
then every `U ⊆ Cᶜ` works (`IsOpen.mem_nhdsSet`, `Filter.eventually_smallSets`). That the disk
misses `C` comes from `Disk.cases`:
* `thin_space`: off the points mapped to `X`, `Y`, a point of `|K|` mapped into the disk lies on
  `θ₊` (in `relint σ'`), in some `relint σⱼ`, `j ≤ i` (strongly clean points of `δ(γ)`), or is a
  `pt l`;
* `thin_face`: a point of `σ'` mapped into the disk is on `θ₊ ⊆ Tp(int I)` or is a `pt l`
  (`Disk.face_cases`); `Tp(int I)` is relatively open in `σ'` (it is `Tp⁻¹`-preimage of `int I`
  in the affine hull of `σ'`);
* `thin_coin`: the coincidence images of `g` on the top cells are finitely many
  (`StepInv.finite_coincidence_images`); one in the disk has `r` distinct preimages, so it is
  neither on `θ₊` off `X, Y` (unique preimage), nor on `δ(γ)` off `X, Y` (at most `i + 1 < r`
  preimages, one in each `σⱼ`, `j ≤ i`), nor a `g (pt l)`;
* `thin_meet`: a point of `g(Tp(I)) ∩ δ(Tm(I))` in the disk is `X` or `Y` (a point of `θ₊` off
  its ends has a unique preimage, but points of `δ(I)` have one in `relint σ₀`; points of
  `relint σ'` are not in `relint σⱼ`, `j ≤ i`; `Tp(I)` misses the `pt l`);
* `thin_last` (`i + 2 = r`): at each point `z` of `δ(γ)` (clean: strongly clean off `X`, `Y`,
  and `X`, `Y` by `StepInv.eq_x_of_eq_X`), invariant 6 (`BallInv.clean`) puts
  `⋂_{j ≤ i} g(relint σⱼ)` into `δ(I)` near `z`, hence into `δ(Tm(int I))` (`δ` is a homeomorphism
  of `I` onto its image and `Tm(int I)` is open); the rest of the disk misses the compact
  `⋂_{j ≤ i} g(σⱼ)`: a point `g (pt l)` there would have its unique preimage in `σ₀ ∩ σ₁` for
  `i ≥ 1`, or in `σ₀` with `dim ρ l = d - 2 > dim σ₀` for `i = 0` (`dd_i0_add_three_le`).
-/

noncomputable section

open Set Filter Topology Module Finset

namespace AdmissiblePrescribable

namespace DisjData

variable {r d : ℕ} {D : DisjData r d}

/-- Two faces of the cell `σ` with a common point are the same face. -/
private theorem thin_eq_of_mem_face {j k : Fin r} {p : Fin (D.N + 1) → ℝ}
    (hj : p ∈ face (D.σ j)) (hk : p ∈ face (D.σ k)) : j = k := by
  by_contra hjk
  obtain ⟨v, hv⟩ := supp_nonempty_of_mem_simplex hj.1
  exact Finset.disjoint_left.1 (D.exact.2.1 j k hjk) (hj.2 hv) (hk.2 hv)

/-- The points of a coincidence on pairwise disjoint faces are pairwise distinct. -/
private theorem thin_inj_of_mem_interPts {g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ}
    {ν : Fin r → Finset (Fin (D.N + 1))} (hν : ∀ j k, j ≠ k → Disjoint (ν j) (ν k))
    {x : Fin r → Fin (D.N + 1) → ℝ} (hx : x ∈ interPts g ν) {j k : Fin r} (h : x j = x k) :
    j = k := by
  by_contra hne
  have hdisj := disjoint_supp_of_mem_interPts hν hx hne
  rw [h, Finset.disjoint_self_iff_empty] at hdisj
  exact (supp_nonempty_of_mem_simplex (hx.1 k).1).ne_empty hdisj

/-- A point of a top-cell coincidence of `g` is not the image of a point with a unique preimage
in `|K|`. -/
private theorem thin_not_uniq {g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ}
    {ν : Fin r → Finset (Fin (D.N + 1))} (hν : IsCell D.K D.dd ((r - 1) * d) ν)
    {x : Fin r → Fin (D.N + 1) → ℝ} (hx : x ∈ interPts g ν) (k : Fin r)
    {p : Fin (D.N + 1) → ℝ} (huniq : ∀ q ∈ D.K.space, g q = g p → q = p) (hk : g (x k) = g p) :
    False := by
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 D.two_le
  obtain ⟨j, hj⟩ := exists_ne k
  have hxj : x j = p := huniq _ (face_subset_space (hν.1.1 j) (hx.1 j)) (by rw [hx.2 j k, hk])
  have hxk : x k = p := huniq _ (face_subset_space (hν.1.1 k) (hx.1 k)) hk
  exact hj (thin_inj_of_mem_interPts hν.1.2.1 hx (hxj.trans hxk.symm))

/-- `X` is clean. -/
private theorem thin_isClean_X {i : ℕ} {g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ}
    (hg : D.StepInv i g) : D.IsClean i g D.X := by
  intro j _
  refine ⟨D.x j, D.x_mem_openFace j, hg.g_x j, fun u hu hgu => ?_⟩
  obtain ⟨j', rfl⟩ := hg.eq_x_of_eq_X (face_subset_space (D.exact.1 j) hu) hgu
  rw [thin_eq_of_mem_face hu (openFace_subset_face _ (D.x_mem_openFace j'))]

/-- `Y` is clean. -/
private theorem thin_isClean_Y {i : ℕ} {g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ}
    (hg : D.StepInv i g) : D.IsClean i g D.Y := by
  intro j _
  refine ⟨D.y j, D.y_mem_openFace j, hg.g_y j, fun u hu hgu => ?_⟩
  obtain ⟨j', rfl⟩ := hg.eq_y_of_eq_Y (face_subset_space (D.exact.1 j) hu) hgu
  rw [thin_eq_of_mem_face hu (openFace_subset_face _ (D.y_mem_openFace j'))]

namespace Paths

variable {i : ℕ} {hi : i + 1 < r} {g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ}
  {δ : (Fin (D.qq i) → ℝ) → Fin d → ℝ} {wX wY : Fin (D.qq i) → ℝ}
  {AX AY : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ} {P : D.Paths i hi g δ wX wY AX AY}

namespace Disk

/-- Thinness: the only images of top-cell coincidences of `g` in `U` are `X` and `Y`. -/
theorem thin_coin (hg : D.StepInv i g) (hδ : D.BallInv i g δ wX wY AX AY) (Q : P.Disk) :
    ∀ᶠ U in (𝓝ˢ Q.disk).smallSets, ∀ ν, IsCell D.K D.dd ((r - 1) * d) ν →
      ∀ x ∈ interPts g ν, ∀ k, g (x k) ∈ U → g (x k) = D.X ∨ g (x k) = D.Y := by
  set F := {z : Fin d → ℝ | ∃ ν, IsCell D.K D.dd ((r - 1) * d) ν ∧
    ∃ w ∈ interPts g ν, ∃ k, g (w k) = z}
  have hC : IsClosed (F \ {D.X, D.Y}) := hg.finite_coincidence_images.sdiff.isClosed
  have hdisk : Q.disk ⊆ (F \ {D.X, D.Y})ᶜ := by
    rintro z hz ⟨⟨ν, hν, x, hx, k, rfl⟩, hXY⟩
    apply hXY
    have hxk : x k ∈ D.K.space := face_subset_space (hν.1.1 k) (hx.1 k)
    rcases Q.cases hg hδ hxk hz with h | h | ⟨hθ, hx', hy'⟩ | ⟨w, hw, hwX, hwY, hδw⟩ | ⟨l, hl⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact (thin_not_uniq hν hx k (P.uniq _ hθ hx' hy') rfl).elim
    · exfalso
      have hcl : ∀ m, ∃ j : Fin r, (j : ℕ) ≤ i ∧ x m ∈ openFace (D.σ j) ∧
          ∀ p' ∈ face (D.σ j), g p' = δ w → p' = x m := fun m =>
        P.sclean w hw hwX hwY (x m) (face_subset_space (hν.1.1 m) (hx.1 m))
          (by rw [hx.2 m k, hδw])
      choose j hji hjo hju using hcl
      have hinj : Function.Injective fun m => (⟨j m, by have := hji m; omega⟩ : Fin (i + 1)) := by
        intro m m' hmm'
        have hjj : j m = j m' := Fin.ext (Fin.mk.inj hmm')
        have hxm : x m' = x m :=
          hju m (x m') (hjj ▸ openFace_subset_face _ (hjo m')) (by rw [hx.2 m' k, hδw])
        exact (thin_inj_of_mem_interPts hν.1.2.1 hx hxm).symm
      have := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin] at this
      omega
    · exact (thin_not_uniq hν hx k (Q.pt_uniq l) (by rw [hl])).elim
  filter_upwards [eventually_smallSets_subset.2 (hC.isOpen_compl.mem_nhdsSet.2 hdisk)] with U hU
  intro ν hν x hx k hk
  by_contra hcon
  push Not at hcon
  exact hU hk ⟨⟨ν, hν, x, hx, k, rfl⟩, by simp [hcon.1, hcon.2]⟩

variable {Q : P.Disk}

namespace Tubes

/-- Thinness: the two tubes meet over `U` only near `X` and `Y`. -/
theorem thin_meet (hg : D.StepInv i g) (hδ : D.BallInv i g δ wX wY AX AY) (T : Q.Tubes) :
    ∀ ρ₁ > 0, ∀ᶠ U in (𝓝ˢ Q.disk).smallSets, ∀ u ∈ unitCube _,
      ∀ v ∈ unitCube (D.qq i), g (T.Tp u) = δ (T.Tm v) → g (T.Tp u) ∈ U →
        dist (g (T.Tp u)) D.X < ρ₁ ∨ dist (g (T.Tp u)) D.Y < ρ₁ := by
  intro ρ₁ hρ₁
  have hTpK : MapsTo T.Tp (unitCube _) D.K.space := fun u hu =>
    face_subset_space (D.exact.1 _) (openFace_subset_face _ (T.Tp_sub ⟨u, hu, rfl⟩))
  have hTmI : MapsTo T.Tm (unitCube (D.qq i)) (unitCube (D.qq i)) := fun v hv =>
    interior_subset (T.Tm_sub ⟨v, hv, rfl⟩)
  have hc1 : IsCompact ((fun u => g (T.Tp u)) '' unitCube _) :=
    (isCompact_unitCube _).image_of_continuousOn
      (hg.continuousOn.comp (T.Tp_pl.continuousOn.mono (subset_univ _)) hTpK)
  have hc2 : IsCompact ((fun v => δ (T.Tm v)) '' unitCube (D.qq i)) :=
    (isCompact_unitCube _).image_of_continuousOn
      (hδ.pl.continuousOn.comp (T.Tm_pl.continuousOn.mono (subset_univ _)) hTmI)
  set C := ((fun u => g (T.Tp u)) '' unitCube _ ∩ (fun v => δ (T.Tm v)) '' unitCube (D.qq i)) ∩
    {z | ρ₁ ≤ dist z D.X ∧ ρ₁ ≤ dist z D.Y}
  have hC : IsClosed C := (hc1.isClosed.inter hc2.isClosed).inter
    ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le continuous_const (continuous_id.dist continuous_const)))
  have hdisk : Q.disk ⊆ Cᶜ := by
    rintro z hz ⟨⟨⟨u, hu, rfl⟩, ⟨v, hv, hvu⟩⟩, hX, hY⟩
    beta_reduce at hz hvu hX hY
    have hpo : T.Tp u ∈ openFace (D.σ ⟨i + 1, hi⟩) := T.Tp_sub ⟨u, hu, rfl⟩
    rcases Q.cases hg hδ (hTpK hu) hz with h | h | ⟨hθ, hx', hy'⟩ | ⟨w, hw, hwX, hwY, hδw⟩ |
        ⟨l, hl⟩
    · rw [h, dist_self] at hX
      linarith
    · rw [h, dist_self] at hY
      linarith
    · obtain ⟨q, hq, hgq⟩ := hδ.sub D.i0 (Nat.zero_le _) ⟨T.Tm v, hTmI hv, rfl⟩
      have hqp : q = T.Tp u := P.uniq _ hθ hx' hy' q
        (face_subset_space (D.exact.1 _) (openFace_subset_face _ hq)) (by rw [hgq, hvu])
      rw [hqp] at hq
      have := congrArg Fin.val
        (thin_eq_of_mem_face (openFace_subset_face _ hq) (openFace_subset_face _ hpo))
      simp [DisjData.i0] at this
    · obtain ⟨j, hj, hjo, -⟩ := P.sclean w hw hwX hwY _ (hTpK hu) hδw
      have := congrArg Fin.val
        (thin_eq_of_mem_face (openFace_subset_face _ hjo) (openFace_subset_face _ hpo))
      simp only at this
      omega
    · exact T.pt_notMem l ⟨u, hu, hl⟩
  filter_upwards [eventually_smallSets_subset.2 (hC.isOpen_compl.mem_nhdsSet.2 hdisk)] with U hU
  intro u hu v hv huv hgU
  by_contra hcon
  push Not at hcon
  exact hU hgU ⟨⟨⟨u, hu, rfl⟩, ⟨v, hv, huv.symm⟩⟩, hcon⟩

/-- Thinness, for the last step: over `U`, the intersection of the images of the open faces
`σⱼ`, `j ≤ i`, lies in the tube `δ(Tm(I))`. -/
theorem thin_last (hg : D.StepInv i g) (hδ : D.BallInv i g δ wX wY AX AY) (T : Q.Tubes)
    (hi2 : i + 2 = r) :
    ∀ᶠ U in (𝓝ˢ Q.disk).smallSets, ∀ z ∈ U,
      (∀ j : Fin r, (j : ℕ) ≤ i → ∃ p ∈ openFace (D.σ j), g p = z) →
        ∃ v ∈ unitCube (D.qq i), δ (T.Tm v) = z := by
  rw [eventually_smallSets_forall, eventually_nhdsSet_iff_forall]
  intro z₀ hz₀
  set Z := ⋂ j : Fin r, ⋂ (_ : (j : ℕ) ≤ i), g '' face (D.σ j)
  have hZ : IsClosed Z := isClosed_iInter fun j => isClosed_iInter fun _ =>
    ((isCompact_closedFace _).image_of_continuousOn
      (hg.continuousOn.mono (face_subset_space (D.exact.1 j)))).isClosed
  by_cases hz₀Z : z₀ ∉ Z
  · filter_upwards [hZ.isOpen_compl.mem_nhds hz₀Z] with z hz hzσ
    refine (hz (mem_iInter₂.2 fun j hj => ?_)).elim
    obtain ⟨p, hp, hgp⟩ := hzσ j hj
    exact ⟨p, openFace_subset_face _ hp, hgp⟩
  rw [not_not] at hz₀Z
  -- `z₀` is the image of a point of `int I` under `δ ∘ Tm`, and it is clean
  have key : ∃ v₀ ∈ interior (unitCube (D.qq i)), δ (T.Tm v₀) = z₀ ∧ D.IsClean i g z₀ := by
    obtain ⟨p₀, hp₀, hgp₀⟩ := mem_iInter₂.1 hz₀Z D.i0 (Nat.zero_le _)
    have hp₀K : p₀ ∈ D.K.space := face_subset_space (D.exact.1 _) hp₀
    rcases Q.cases hg hδ hp₀K (hgp₀ ▸ hz₀) with h | h | ⟨hθ, -, -⟩ | ⟨w, hw, hwX, hwY, hδw⟩ |
        ⟨l, rfl⟩
    · refine ⟨T.uXm, T.uXm_mem, by rw [T.Tm_uXm, hδ.δ_wX, ← h, hgp₀], ?_⟩
      rw [← hgp₀, h]
      exact thin_isClean_X hg
    · refine ⟨T.uYm, T.uYm_mem, by rw [T.Tm_uYm, hδ.δ_wY, ← h, hgp₀], ?_⟩
      rw [← hgp₀, h]
      exact thin_isClean_Y hg
    · have := congrArg Fin.val (thin_eq_of_mem_face hp₀ (openFace_subset_face _ (P.θ_sub hθ)))
      simp [DisjData.i0] at this
    · obtain ⟨v₀, hv₀, hv₀w⟩ := T.γ_sub hw
      refine ⟨v₀, hv₀, by rw [hv₀w, ← hδw, hgp₀], ?_⟩
      rw [← hgp₀, hδw]
      intro j hj
      obtain ⟨u, hu, hgu⟩ := hδ.sub j hj ⟨w, interior_subset (P.γ_sub hw), rfl⟩
      obtain ⟨j', -, hj'o, hj'u⟩ := P.sclean w hw hwX hwY u
        (face_subset_space (D.exact.1 j) (openFace_subset_face _ hu)) hgu
      obtain rfl := thin_eq_of_mem_face (openFace_subset_face _ hj'o) (openFace_subset_face _ hu)
      exact ⟨u, hu, hgu, hj'u⟩
    · exfalso
      rcases Nat.eq_zero_or_pos i with hi0 | hi0
      · have h1 := D.dd_i0_add_three_le (by omega)
        have h2 := (Q.ρ_mem l).2
        have h3 : Q.ρ l ⊆ D.σ D.i0 := by
          rw [← (Q.pt_mem l).2]
          exact hp₀.2
        have h4 := Finset.card_le_card h3
        rw [D.card_σ] at h4
        omega
      · obtain ⟨p₁, hp₁, hgp₁⟩ := mem_iInter₂.1 hz₀Z ⟨1, by omega⟩ (by simp only; omega)
        have := Q.pt_uniq l p₁ (face_subset_space (D.exact.1 _) hp₁) (hgp₁.trans hgp₀.symm)
        rw [this] at hp₁
        have := congrArg Fin.val (thin_eq_of_mem_face hp₀ hp₁)
        simp [DisjData.i0] at this
  obtain ⟨v₀, hv₀, hδv₀, hcl⟩ := key
  have hv₀I : T.Tm v₀ ∈ unitCube (D.qq i) :=
    interior_subset (T.Tm_sub ⟨v₀, interior_subset hv₀, rfl⟩)
  have h1 := hδ.clean z₀ ⟨T.Tm v₀, T.Tm_sub ⟨v₀, interior_subset hv₀, rfl⟩, hδv₀⟩ hcl
  -- `Tm (int I)` is open, and the compact `δ (I \ Tm (int I))` misses `z₀`
  have hW : IsOpen (T.Tm '' interior (unitCube (D.qq i))) := by
    have : T.Tm '' interior (unitCube (D.qq i)) = T.Tminv ⁻¹' interior (unitCube (D.qq i)) := by
      ext w
      constructor
      · rintro ⟨v, hv, rfl⟩
        rwa [Set.mem_preimage, T.Tminv_Tm]
      · intro hw
        exact ⟨T.Tminv w, hw, T.Tm_Tminv w⟩
    rw [this]
    exact isOpen_interior.preimage (continuousOn_univ.1 T.Tminv_pl.continuousOn)
  have hC : IsClosed (δ '' (unitCube (D.qq i) \ T.Tm '' interior (unitCube (D.qq i)))) :=
    (((isCompact_unitCube _).diff hW).image_of_continuousOn
      (hδ.pl.continuousOn.mono sdiff_subset)).isClosed
  have hz₀C : z₀ ∉ δ '' (unitCube (D.qq i) \ T.Tm '' interior (unitCube (D.qq i))) := by
    rintro ⟨v', ⟨hv'I, hv'W⟩, hv'⟩
    exact hv'W ⟨v₀, hv₀, (hδ.inj hv'I hv₀I (hv'.trans hδv₀.symm)).symm⟩
  filter_upwards [h1, hC.isOpen_compl.mem_nhds hz₀C] with z hz1 hz2 hzσ
  obtain ⟨v', hv'I, hv'z⟩ := hz1 fun j hj => hzσ j hj
  by_cases hv'W : v' ∈ T.Tm '' interior (unitCube (D.qq i))
  · obtain ⟨v'', hv'', rfl⟩ := hv'W
    exact ⟨v'', interior_subset hv'', hv'z⟩
  · exact (hz2 ⟨v', ⟨hv'I, hv'W⟩, hv'z⟩).elim

variable {T : Q.Tubes}

namespace Balls

/-- Thinness: points mapped into `U` lie in a cone `upCone σⱼ`, `j ≤ i + 1`, in a ball, or are
mapped near `X` or `Y`. -/
theorem thin_space (hg : D.StepInv i g) (hδ : D.BallInv i g δ wX wY AX AY) (B : T.Balls) :
    ∀ ρ₁ > 0, ∀ᶠ U in (𝓝ˢ Q.disk).smallSets, ∀ p ∈ D.K.space, g p ∈ U →
      (∃ j : Fin r, (j : ℕ) ≤ i + 1 ∧ p ∈ upCone (D.σ j)) ∨ (∃ l, p ∈ B.ball l) ∨
        dist (g p) D.X < ρ₁ ∨ dist (g p) D.Y < ρ₁ := by
  intro ρ₁ hρ₁
  set O : Set (Fin (D.N + 1) → ℝ) :=
    (⋃ j : Fin r, ⋃ (_ : (j : ℕ) ≤ i + 1), ⋂ v ∈ D.σ j, {p | 0 < p v}) ∪
      ⋃ l, Metric.ball (Q.pt l) (B.rad l)
  have hO : IsOpen O := (isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
      isOpen_biInter_finset fun v _ => isOpen_lt continuous_const (continuous_apply v)).union
    (isOpen_iUnion fun _ => Metric.isOpen_ball)
  set C := g '' (D.K.space \ O) ∩ {z | ρ₁ ≤ dist z D.X ∧ ρ₁ ≤ dist z D.Y}
  have hC : IsClosed C := ((D.K.isCompact_space.diff hO).image_of_continuousOn
      (hg.continuousOn.mono sdiff_subset)).isClosed.inter
    ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le continuous_const (continuous_id.dist continuous_const)))
  have hmemO : ∀ p, ∀ j : Fin r, p ∈ openFace (D.σ j) → (j : ℕ) ≤ i + 1 → p ∈ O := by
    intro p j hp hj
    refine Or.inl (mem_iUnion₂.2 ⟨j, hj, mem_iInter₂.2 fun v hv => ?_⟩)
    rw [← hp.2] at hv
    exact lt_of_le_of_ne (hp.1.1 v) (mem_supp.1 hv).symm
  have hdisk : Q.disk ⊆ Cᶜ := by
    rintro z hz ⟨⟨p, ⟨hpK, hpO⟩, rfl⟩, hX, hY⟩
    rcases Q.cases hg hδ hpK hz with h | h | ⟨hθ, -, -⟩ | ⟨w, hw, hwX, hwY, hδw⟩ | ⟨l, rfl⟩
    · rw [h, dist_self] at hX
      linarith
    · rw [h, dist_self] at hY
      linarith
    · exact hpO (hmemO p _ (P.θ_sub hθ) le_rfl)
    · obtain ⟨j, hj, hjo, -⟩ := P.sclean w hw hwX hwY p hpK hδw
      exact hpO (hmemO p j hjo (by omega))
    · exact hpO (Or.inr (mem_iUnion.2 ⟨l, Metric.mem_ball_self (B.rad_pos l)⟩))
  filter_upwards [eventually_smallSets_subset.2 (hC.isOpen_compl.mem_nhdsSet.2 hdisk)] with U hU
  intro p hpK hgp
  by_contra hcon
  push Not at hcon
  obtain ⟨hcone, hball, hX, hY⟩ := hcon
  refine hU hgp ⟨⟨p, ⟨hpK, ?_⟩, rfl⟩, hX, hY⟩
  rintro (hp | hp)
  · obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.1 hp
    refine hcone j hj ⟨⟨hpK.1, hpK.2.1⟩, fun v hv => mem_supp.2 ?_⟩
    have hpv : 0 < p v := mem_iInter₂.1 hpj v hv
    exact hpv.ne'
  · obtain ⟨l, hl⟩ := mem_iUnion.1 hp
    exact hball l ⟨hpK, hl⟩

/-- Thinness: points of `σ'` mapped into `U` lie in the tube or in a ball. -/
theorem thin_face (hg : D.StepInv i g) (hδ : D.BallInv i g δ wX wY AX AY) (B : T.Balls) :
    ∀ᶠ U in (𝓝ˢ Q.disk).smallSets, ∀ p ∈ face (D.σ ⟨i + 1, hi⟩), g p ∈ U →
      p ∈ T.Tp '' interior (unitCube _) ∨ ∃ l, p ∈ B.ball l := by
  set O : Set (Fin (D.N + 1) → ℝ) := {p | B.cut p < 0} ∪ ⋃ l, Metric.ball (Q.pt l) (B.rad l)
  have hO : IsOpen O :=
    (isOpen_lt (continuousOn_univ.1 B.cut_pl.continuousOn) continuous_const).union
      (isOpen_iUnion fun _ => Metric.isOpen_ball)
  have hσK : face (D.σ ⟨i + 1, hi⟩) ⊆ D.K.space := face_subset_space (D.exact.1 _)
  set C := g '' (face (D.σ ⟨i + 1, hi⟩) \ O)
  have hC : IsClosed C := (((isCompact_closedFace _).diff hO).image_of_continuousOn
    (hg.continuousOn.mono (sdiff_subset.trans hσK))).isClosed
  have hdisk : Q.disk ⊆ Cᶜ := by
    rintro z hz ⟨p, ⟨hp, hpO⟩, rfl⟩
    rcases Q.face_cases hg hδ hp hz with hθ | ⟨l, rfl⟩
    · exact hpO (Or.inl ((B.cut_face_lt _ hp).2 (T.θ_sub hθ)))
    · exact hpO (Or.inr (mem_iUnion.2 ⟨l, Metric.mem_ball_self (B.rad_pos l)⟩))
  filter_upwards [eventually_smallSets_subset.2 (hC.isOpen_compl.mem_nhdsSet.2 hdisk)] with U hU
  intro p hp hgp
  by_contra hcon
  push Not at hcon
  refine hU hgp ⟨p, ⟨hp, ?_⟩, rfl⟩
  rintro (hcut | hb)
  · exact hcon.1 ((B.cut_face_lt p hp).1 hcut)
  · obtain ⟨l, hl⟩ := mem_iUnion.1 hb
    exact hcon.2 l ⟨hσK hp, hl⟩

end Balls

end Tubes

end Disk

end Paths

end DisjData

end AdmissiblePrescribable
