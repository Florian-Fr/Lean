module

public import TopComb.LowestHandles.Strips

/-!
# Separation of a critical point from the critical points of lower index

Let `f` be a Morse function on a strip `f⁻¹[a, b]` whose critical points have the index `ℓ`, except
for one point `q` of index `ℓ + 1`. If the homology of the strip relative to its lower end does not
vanish in degree `ℓ + 1`, then `f` can be modified inside the strip so that `q` becomes the lowest
critical point.

The hypothesis forces the intersection numbers of the attaching sphere of `q` with the belt spheres
of the points of index `ℓ` to vanish (`TopComb.LowestHandles.count_eq_zero_of_ne_zero`). The Whitney
trick makes the two spheres of a pair disjoint (`TopComb.LowestHandles.exists_disjoint`), and then
the lower point can be raised above `q`. The homological hypothesis is inherited by the strip below
the raised point, so the argument can be repeated.
-/

@[expose] public section

noncomputable section

open Set Filter CategoryTheory Limits DifferentialGeometry.Topology
  DifferentialGeometry.Topology.Homology DifferentialGeometry.Topology.Morse
  DifferentialGeometry.Topology.Morse.Handle.Middle.Homology
open DifferentialGeometry.Topology.Morse.Attachment.ModelCell (morseNorm negPart)

open scoped Manifold ContDiff

namespace TopComb.LowestHandles

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] {f g : M → ℝ} {a b d : ℝ} {ℓ : ℕ}

/-- A multiple of an integral combination. -/
theorem zsmul_sum_zsmul {G : Type*} [AddCommGroup G] {ι : Type*} (s : Finset ι) (m : ℤ)
    (c : ι → ℤ) (x : ι → G) : m • ∑ i ∈ s, c i • x i = ∑ i ∈ s, (m * c i) • x i := by
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_smul _ _ _

omit [T2Space M] [I.Boundaryless] in
/-- The levels of the critical points of a block configuration. -/
theorem levels (B : BlockConfig I f a b ℓ) {x : M} (hx : x ∈ B.crit) :
    (morseIndex I f x = ℓ ∧ f x = B.α) ∨ (morseIndex I f x = ℓ + 1 ∧ f x = B.β) ∨
      (ℓ + 1 < morseIndex I f x ∧ B.β < f x) := by
  have h1 := B.hmin x hx
  rcases (by omega : morseIndex I f x = ℓ ∨ morseIndex I f x = ℓ + 1 ∨
      ℓ + 1 < morseIndex I f x) with h | h | h
  · exact Or.inl ⟨h, B.hP x hx h⟩
  · exact Or.inr (Or.inl ⟨h, B.hQ x hx h⟩)
  · exact Or.inr (Or.inr ⟨h, B.hhigh x hx h⟩)

omit [T2Space M] [I.Boundaryless] in
/-- The two conditions on the scale of a block configuration. -/
theorem scale (B : BlockConfig I f a b ℓ) (x : M) (hx : x ∈ B.crit) :
    (B.D.chart x hx).r₀ ^ 2 < 2 * B.ε ∧ 8 * B.ε < B.D.rm x hx ^ 2 :=
  ⟨B.hr₀ x hx, B.hrm x hx⟩

/-- **The scale of a block configuration can be made small**, without changing the attaching
spheres and the intersection numbers. -/
theorem exists_small_scale (hf : MorseStrip I f a b) (B : BlockConfig I f a b ℓ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ B' : BlockConfig I f a b ℓ, B'.crit = B.crit ∧ B'.α = B.α ∧ B'.β = B.β ∧ B'.c = B.c ∧
      B'.ε ≤ δ ∧ B'.lowerIndexCriticalPoints = B.lowerIndexCriticalPoints ∧
      B'.upperIndexCriticalPoints = B.upperIndexCriticalPoints ∧
      (∀ q ∈ B.upperIndexCriticalPoints, ∀ y : EuclideanSpace ℝ (Fin (ℓ + 1)), y ≠ 0 →
        B'.D.leftSphereMap q (ℓ + 1) B'.ε B.c y = B.D.leftSphereMap q (ℓ + 1) B.ε B.c y) ∧
      ∀ p ∈ B.lowerIndexCriticalPoints, ∀ q ∈ B.upperIndexCriticalPoints,
        (B'.pairTransverse p q ↔ B.pairTransverse p q) ∧
          B'.count p q = B.count p q ∧ B'.zerosCard p q = B.zerosCard p q := by
  have hε : 0 < min B.ε δ := lt_min B.hε hδ
  obtain ⟨B', hcrit, hα, hβ, hc, hε', -, -, -, -, -, h1, h2⟩ :=
    BlockConfig.exists_shrink hf B hε (min_le_left _ _) (ρ := 8 * min B.ε δ + 1)
      (by linarith) (by nlinarith)
  exact ⟨B', hcrit, hα, hβ, hc, hε'.le.trans (min_le_right _ _),
    B.lowerIndexCriticalPoints_eq_of_crit_eq hcrit,
    B.upperIndexCriticalPoints_eq_of_crit_eq hcrit, h1, h2⟩

omit [T2Space M] [I.Boundaryless] in
/-- The critical points on the lower level are those of index `ℓ`. -/
theorem filter_lower [DecidableEq ℝ] (B : BlockConfig I f a b ℓ) :
    B.crit.filter (fun x => f x = B.α) = B.lowerIndexCriticalPoints := by
  have h1 := B.hαc
  have h2 := B.hcβ
  have h3 := B.hε
  ext x
  rw [Finset.mem_filter, B.mem_lowerIndexCriticalPoints]
  refine ⟨fun ⟨hx, h⟩ => ⟨hx, ?_⟩, fun ⟨hx, h⟩ => ⟨hx, B.hP x hx h⟩⟩
  rcases levels B hx with h' | h' | h'
  · exact h'.1
  · linarith [h'.2]
  · linarith [h'.2]

omit [T2Space M] [I.Boundaryless] in
/-- The critical points on the upper level are those of index `ℓ + 1`. -/
theorem filter_upper [DecidableEq ℝ] (B : BlockConfig I f a b ℓ) :
    B.crit.filter (fun x => f x = B.β) = B.upperIndexCriticalPoints := by
  have h1 := B.hαc
  have h2 := B.hcβ
  have h3 := B.hε
  ext x
  rw [Finset.mem_filter, B.mem_upperIndexCriticalPoints]
  refine ⟨fun ⟨hx, h⟩ => ⟨hx, ?_⟩, fun ⟨hx, h⟩ => ⟨hx, B.hQ x hx h⟩⟩
  rcases levels B hx with h' | h' | h'
  · linarith [h'.2]
  · exact h'.1
  · linarith [h'.2]

/-- **The discs of the points of index `ℓ`** form a basis of `H_ℓ(f⁻¹[a, c], f⁻¹(a))`. -/
theorem lower_basis (hf : MorseStrip I f a b) (B : BlockConfig I f a b ℓ)
    (haα : a < B.α - B.ε) (hℓ : 1 ≤ ℓ)
    (g : relativeHomology integerCoefficients (TopCat.of (ULift (Disk ℓ)))
      (ULift.down ⁻¹' diskSphere ℓ) ℓ) (hg : isGen g) :
    (∀ y : relativeHomologyPair (f ⁻¹' Icc a B.c) (f ⁻¹' {a}) ℓ, ∃ v : M → ℤ,
      y = ∑ x ∈ B.lowerIndexCriticalPoints,
        v x • discClass (f ⁻¹' Icc a B.c) (f ⁻¹' {a}) (B.D.leftDiscMap x ℓ B.ε a) g) ∧
    ∀ v : M → ℤ, ∑ x ∈ B.lowerIndexCriticalPoints,
        v x • discClass (f ⁻¹' Icc a B.c) (f ⁻¹' {a}) (B.D.leftDiscMap x ℓ B.ε a) g = 0 →
      ∀ x ∈ B.lowerIndexCriticalPoints, v x = 0 := by
  classical
  have h1 := B.hαc
  have h2 := B.hcβ
  have h3 := B.hε
  have h4 := B.hβb
  have key := GradientLikeStrip.slab_discClass_basis hf.smooth B.D B.hε (scale B) le_rfl haα
    B.hαc (t' := B.c) (by linarith)
    (fun x hx hx' => by
      rcases levels B hx with h | h | h
      · exact h.2
      · linarith [h.2, hx'.2]
      · linarith [h.2, hx'.2])
    (fun y hy w hw hmem => by
      have h5 := abs_lt.1 (abs_sub_lt_of_mem_smallBall B.D (scale B) hw hmem)
      rcases hy with hy | hy
      · rcases levels B hw with h | h | h <;> linarith [h.2, hy.2]
      · exact B.hlev y ⟨hy.1, hy.2.trans h2.le⟩ w hw hmem)
    (μ := ℓ)
    (fun x hx h => by
      rw [← (B.D.chart x hx).hkidx]
      exact (B.mem_lowerIndexCriticalPoints.1 (filter_lower B ▸ Finset.mem_filter.2 ⟨hx, h⟩)).2)
    hℓ g hg
  rwa [Set.Icc_self, filter_lower] at key

omit [T2Space M] [I.Boundaryless] in
/-- The slab between the middle level and a level `t` contains only the critical points of index
`ℓ + 1`, if there are no critical points of higher index below the level `t`. -/
theorem upper_slab (B : BlockConfig I f a b ℓ) {t : ℝ}
    (hhigh : ∀ x ∈ B.crit, ℓ + 1 < morseIndex I f x → t + B.ε ≤ f x) :
    (∀ x ∈ B.crit, f x ∈ Icc B.c t → f x = B.β) ∧
    (∀ y, f y ∈ Icc B.c (B.β - B.ε) ∪ Icc (B.β + B.ε) t → ∀ w hw, y ∉ B.D.smallBall w hw) ∧
    ∀ x (hx : x ∈ B.crit), f x = B.β → (B.D.chart x hx).k = ℓ + 1 := by
  classical
  have h1 := B.hαc
  have h2 := B.hcβ
  have h3 := B.hε
  refine ⟨fun x hx hx' => ?_, fun y hy w hw hmem => ?_, fun x hx h => ?_⟩
  · rcases levels B hx with h | h | h
    · linarith [h.2, hx'.1]
    · exact h.2
    · linarith [hhigh x hx h.1, hx'.2]
  · have h5 := abs_lt.1 (abs_sub_lt_of_mem_smallBall B.D (scale B) hw hmem)
    rcases hy with hy | hy
    · exact B.hlev y ⟨h1.le.trans hy.1, hy.2⟩ w hw hmem
    · rcases levels B hw with h | h | h
      · linarith [h.2, hy.1]
      · linarith [h.2, hy.1]
      · linarith [hhigh w hw h.1, hy.2]
  · rw [← (B.D.chart x hx).hkidx]
    exact (B.mem_upperIndexCriticalPoints.1 (filter_upper B ▸ Finset.mem_filter.2 ⟨hx, h⟩)).2

/-- **The discs of the points of index `ℓ + 1`** form a basis of `H_{ℓ+1}(f⁻¹[a, t], f⁻¹[a, c])` if
there are no critical points of higher index below the level `t`. -/
theorem upper_basis (hf : MorseStrip I f a b) (B : BlockConfig I f a b ℓ) {t : ℝ}
    (ht : B.β + B.ε < t) (htb : t ≤ b)
    (hhigh : ∀ x ∈ B.crit, ℓ + 1 < morseIndex I f x → t + B.ε ≤ f x)
    (g : relativeHomology integerCoefficients (TopCat.of (ULift (Disk (ℓ + 1))))
      (ULift.down ⁻¹' diskSphere (ℓ + 1)) (ℓ + 1)) (hg : isGen g) :
    (∀ y : relativeHomologyPair (f ⁻¹' Icc a t) (f ⁻¹' Icc a B.c) (ℓ + 1), ∃ v : M → ℤ,
      y = ∑ x ∈ B.upperIndexCriticalPoints, v x • discClass (f ⁻¹' Icc a t) (f ⁻¹' Icc a B.c)
        (B.D.leftDiscMap x (ℓ + 1) B.ε B.c) g) ∧
    ∀ v : M → ℤ, ∑ x ∈ B.upperIndexCriticalPoints,
        v x • discClass (f ⁻¹' Icc a t) (f ⁻¹' Icc a B.c)
          (B.D.leftDiscMap x (ℓ + 1) B.ε B.c) g = 0 →
      ∀ x ∈ B.upperIndexCriticalPoints, v x = 0 := by
  classical
  obtain ⟨h1, h2, h3⟩ := upper_slab B hhigh
  have key := GradientLikeStrip.slab_discClass_basis hf.smooth B.D B.hε (scale B)
    (t := B.c) (by linarith [B.haα, B.hαc, B.hε]) B.hcβ ht htb h1 h2 h3 (by omega) g hg
  rwa [filter_upper] at key

/-- **The boundary of the disc of a point of index `ℓ + 1`** is the class of its attaching sphere,
relative to any subset `A`. -/
theorem tripleBoundary_upper (hf : MorseStrip I f a b) (B : BlockConfig I f a b ℓ) (A : Set M)
    {t : ℝ} (hℓ : 1 ≤ ℓ) (ht : B.β + B.ε < t) (htb : t ≤ b)
    (hhigh : ∀ x ∈ B.crit, ℓ + 1 < morseIndex I f x → t + B.ε ≤ f x) {q : M}
    (hq : q ∈ B.upperIndexCriticalPoints)
    (g : relativeHomology integerCoefficients (TopCat.of (ULift (Disk (ℓ + 1))))
      (ULift.down ⁻¹' diskSphere (ℓ + 1)) (ℓ + 1)) :
    tripleBoundary A (f ⁻¹' Icc a B.c) (f ⁻¹' Icc a t) ℓ
        (discClass (f ⁻¹' Icc a t) (f ⁻¹' Icc a B.c) (B.D.leftDiscMap q (ℓ + 1) B.ε B.c) g) =
      sphereClass (f ⁻¹' Icc a B.c) A (B.D.leftSphereMap q (ℓ + 1) B.ε B.c)
        (boundaryGen g) := by
  obtain ⟨hqc, hqi⟩ := B.mem_upperIndexCriticalPoints.1 hq
  obtain ⟨h1, h2, h3⟩ := upper_slab B hhigh
  obtain ⟨hF, hFY, hFS⟩ := leftDisc_spec hf.smooth B.D B.hε (scale B)
    (by linarith [B.haα, B.hαc, B.hε]) B.hcβ ht htb h1 h2 h3 (by omega) hqc (B.hQ q hqc hqi)
  exact tripleBoundary_discClass _ _ _ hF hFY hFS (leftDiscMap_eq_leftSphereMap B.D q B.ε B.c) g

/-- **Intersection numbers of a sphere of finite order.** If a nonzero multiple of the class of the
attaching sphere of `q` vanishes in `H_ℓ(f⁻¹[a, c], f⁻¹(a))`, then all intersection numbers with the
belt spheres of the points of index `ℓ` vanish. -/
theorem count_eq_zero_of_zsmul (hf : MorseStrip I f a b) (B : BlockConfig I f a b ℓ)
    (htr : B.transverse) (hℓ : 2 ≤ ℓ) {q : M} (hq : q ∈ B.upperIndexCriticalPoints)
    (gS : Homology.singularHomology integerCoefficients (Spheres.liftedSphere ℓ) ℓ)
    (hgS : isGen gS) {m : ℤ} (hm : m ≠ 0)
    (h : m • sphereClass (f ⁻¹' Icc a B.c) (f ⁻¹' {a}) (B.D.leftSphereMap q (ℓ + 1) B.ε B.c) gS
      = 0) {p : M} (hp : p ∈ B.lowerIndexCriticalPoints) : B.count p q = 0 := by
  obtain ⟨B', hcrit, hα, hβ, hc, hε, hP, hQ, hsph, hdat⟩ := exists_small_scale hf B
    (δ := (B.α - a) / 2) (by linarith [B.haα])
  have haα : a < B'.α - B'.ε := by rw [hα]; linarith [B.haα]
  have htr' : B'.transverse := by
    intro p hp q hq
    rw [hP] at hp
    rw [hQ] at hq
    exact (hdat p hp q hq).1.2 (htr p hp q hq)
  rw [← sphereClass_congr _ _ (F := B'.D.leftSphereMap q (ℓ + 1) B'.ε B.c) (fun z hz =>
    hsph q hq z (by rintro rfl; simp [Spheres.unitSphere] at hz)), ← hc] at h
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  obtain ⟨gD, hgD, -⟩ := exists_disc_generator k (by omega)
  obtain ⟨s, hs, hsum⟩ := B'.sphereClass_eq_sum hf htr' (by omega) haα gS hgS gD hgD
  rw [hsum q (hQ ▸ hq), zsmul_sum_zsmul] at h
  have h1 := (lower_basis hf B' haα (by omega) gD hgD).2 (fun p => m * (s * B'.count p q)) h p
    (hP ▸ hp)
  rw [← (hdat p hp q hq).2.1]
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  exact (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hm)).resolve_left hs0

variable [SigmaCompactSpace M]

/-- **The middle sublevel set below the points of index `ℓ + 1`** has no homology in degree `ℓ + 1`
relative to the lower end. -/
theorem isZero_lower (hf : MorseStrip I f a b) (B : BlockConfig I f a b ℓ) (hℓ : 1 ≤ ℓ) :
    IsZero (relativeHomologyPair (f ⁻¹' Icc a B.c) (f ⁻¹' {a}) (ℓ + 1)) := by
  have h0 := B.haα
  have h1 := B.hαc
  have h2 := B.hcβ
  have h3 := B.hε
  have h4 := B.hβb
  have hac : a < B.c := by linarith
  have hreg : ∀ x, f x = B.c → ¬ IsCriticalPointAt I f x := by
    intro x hx hxc
    rcases levels B ((B.hcrit x).2 ⟨by rw [hx]; exact ⟨hac, by linarith⟩, hxc⟩) with h | h | h <;>
      linarith [h.2]
  have hfc : MorseStrip I f a B.c := hf.substrip le_rfl hac (by linarith) fun x hx => by
    rcases hx with h | h
    · exact hf.regular x (Or.inl h)
    · exact hreg x h
  have := isZero_relativeHomologyPair hfc le_rfl hac (fun x h => hf.regular x (Or.inl h)) (ℓ + 1)
    fun x hx hxc => by
      rcases levels B ((B.hcrit x).2 ⟨⟨hx.1, by linarith [hx.2]⟩, hxc⟩) with h | h | h
      · omega
      · linarith [h.2, hx.2]
      · linarith [h.2, hx.2]
  rwa [Set.Icc_self] at this

/-- **A level above the points of index `ℓ + 1`.** After the scale has been diminished there is a
regular level `t` above the points of index `ℓ + 1` and below the points of higher index. The
homology of the strip relative to the sublevel set of `t` vanishes in degree `ℓ + 1`. -/
theorem exists_top_level (hf : MorseStrip I f a b) (B : BlockConfig I f a b ℓ) (hℓ : 1 ≤ ℓ) :
    ∃ B' : BlockConfig I f a b ℓ, ∃ t, B'.crit = B.crit ∧ B'.c = B.c ∧
      a < B'.α - B'.ε ∧ B'.β + B'.ε < t ∧ t < b ∧
      (∀ x ∈ B'.crit, ℓ + 1 < morseIndex I f x → t + B'.ε ≤ f x) ∧
      IsZero (relativeHomologyPair (f ⁻¹' Icc a b) (f ⁻¹' Icc a t) (ℓ + 1)) ∧
      B'.lowerIndexCriticalPoints = B.lowerIndexCriticalPoints ∧
      B'.upperIndexCriticalPoints = B.upperIndexCriticalPoints ∧
      ∀ p ∈ B.lowerIndexCriticalPoints, ∀ q ∈ B.upperIndexCriticalPoints,
        (B'.pairTransverse p q ↔ B.pairTransverse p q) ∧ B'.count p q = B.count p q := by
  classical
  obtain ⟨δ, hδ, hδle⟩ := exists_scale (B.crit.filter fun y => f y ≠ B.β) f B.β
    fun y hy => (Finset.mem_filter.1 hy).2
  set r := min δ (min (b - B.β) (B.α - a)) with hr
  have hr0 : 0 < r := lt_min hδ (lt_min (by linarith [B.hβb]) (by linarith [B.haα]))
  have hr1 : r ≤ δ := min_le_left _ _
  have hr2 : r ≤ b - B.β := (min_le_right _ _).trans (min_le_left _ _)
  have hr3 : r ≤ B.α - a := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨B', hcrit, hα, hβ, hc, hε, hP, hQ, -, hdat⟩ := exists_small_scale hf B
    (δ := r / 4) (by linarith)
  have hB1 := B'.haα
  have hB2 := B'.hαc
  have hB3 := B'.hcβ
  have hB4 := B'.hε
  have htb : B'.β + r / 2 < b := by rw [hβ]; linarith
  have hhigh : ∀ y ∈ B'.crit, ℓ + 1 < morseIndex I f y → B'.β + r / 2 + B'.ε ≤ f y := by
    intro y hy hyi
    have h1 := B'.hhigh y hy hyi
    have h2 := hδle y (Finset.mem_filter.2 ⟨hcrit ▸ hy, by rw [← hβ]; exact h1.ne'⟩)
    rw [← hβ, abs_of_pos (by linarith)] at h2
    linarith
  refine ⟨B', B'.β + r / 2, hcrit, hc, by rw [hα]; linarith, by linarith, htb, hhigh, ?_, hP, hQ,
    fun p hp q hq => ⟨(hdat p hp q hq).1, (hdat p hp q hq).2.1⟩⟩
  refine isZero_relativeHomologyPair hf (by linarith) htb (fun y hy hyc => ?_) (ℓ + 1)
    fun y hy hyc => ?_
  · have hyB : y ∈ B'.crit := (B'.hcrit y).2 ⟨by rw [hy]; exact ⟨by linarith, htb⟩, hyc⟩
    rcases levels B' hyB with h | h | h
    · linarith [h.2]
    · linarith [h.2]
    · linarith [hhigh y hyB h.1]
  · have hyB : y ∈ B'.crit := (B'.hcrit y).2 ⟨⟨by linarith [hy.1], hy.2⟩, hyc⟩
    rcases levels B' hyB with h | h | h
    · linarith [h.2, hy.1]
    · linarith [h.2, hy.1]
    · omega

/-- **A homology class forces the intersection numbers to vanish.** Let all critical points of the
strip have the index `ℓ`, except for one point `q` of index `ℓ + 1`. If `H_{ℓ+1}(f⁻¹[a, b], f⁻¹(a))`
contains a nonzero element, then the intersection numbers of the attaching sphere of `q` vanish. -/
theorem count_eq_zero_of_ne_zero (hf : MorseStrip I f a b) (B : BlockConfig I f a b ℓ)
    (htr : B.transverse) (hℓ : 2 ≤ ℓ) {q : M} (hQ : B.upperIndexCriticalPoints = {q})
    (hhigh : ∀ x ∈ B.crit, morseIndex I f x ≤ ℓ + 1)
    {z : relativeHomologyPair (f ⁻¹' Icc a b) (f ⁻¹' {a}) (ℓ + 1)} (hz : z ≠ 0)
    {p : M} (hp : p ∈ B.lowerIndexCriticalPoints) : B.count p q = 0 := by
  have hq : q ∈ B.upperIndexCriticalPoints := hQ ▸ Finset.mem_singleton_self q
  obtain ⟨B', hcrit, hα, hβ, hc, hε, hP', hQ', hsph, hdat⟩ := exists_small_scale hf B
    (δ := (b - B.β) / 2) (by linarith [B.hβb])
  have htr' : B'.transverse := by
    intro p hp q hq
    rw [hP'] at hp
    rw [hQ'] at hq
    exact (hdat p hp q hq).1.2 (htr p hp q hq)
  rw [← (hdat p hp q hq).2.1]
  rw [← hP'] at hp
  rw [← hQ'] at hq hQ
  have h0 := B'.haα
  have h1 := B'.hαc
  have h2 := B'.hcβ
  have h3 := B'.hε
  have h4 : B'.β + B'.ε < b := by rw [hβ]; linarith [B.hβb]
  have hac : a < B'.c := by linarith
  have hsub : f ⁻¹' {a} ⊆ f ⁻¹' Icc a B'.c := by
    rintro x rfl
    exact ⟨le_rfl, hac.le⟩
  have hsub' : f ⁻¹' Icc a B'.c ⊆ f ⁻¹' Icc a b :=
    preimage_mono (Icc_subset_Icc_right (by linarith))
  have hvan := isZero_lower hf B' (by omega)
  obtain ⟨gD, hgD, hgS⟩ := exists_disc_generator ℓ (by omega)
  have hhigh' : ∀ x ∈ B'.crit, ℓ + 1 < morseIndex I f x → b + B'.ε ≤ f x := fun x hx h => by
    have := hhigh x (hcrit ▸ hx)
    omega
  obtain ⟨v, hv⟩ := (upper_basis hf B' h4 le_rfl hhigh' gD hgD).1
    (inclPair (subset_refl _) hsub (ℓ + 1) z)
  rw [hQ, Finset.sum_singleton] at hv
  have hv0 : v q ≠ 0 := by
    intro h
    rw [h, zero_smul] at hv
    obtain ⟨y, hy⟩ := triple_exact_mid hsub hsub' (ℓ + 1) z hv
    exact hz (by rw [← hy, (ModuleCat.subsingleton_of_isZero hvan).elim y 0, map_zero])
  refine count_eq_zero_of_zsmul hf B' htr' hℓ hq (boundaryGen gD) hgS hv0 ?_ hp
  rw [← tripleBoundary_upper hf B' _ (by omega) h4 le_rfl hhigh' hq gD, ← map_zsmul, ← hv,
    tripleBoundary_inclPair]

omit [SigmaCompactSpace M] in
/-- **The intersection points can be removed.** If the intersection number of the attaching sphere
of `q` with the belt sphere of `p` vanishes, then the gradient-like field can be chosen so that the
two spheres have no common point. -/
theorem exists_zerosCard_eq_zero (h6 : 6 ≤ n) (hf : MorseStrip I f a b) (hℓ : 2 ≤ ℓ)
    (hℓn : ℓ + 4 ≤ n) (hV : SimplyConnectedSpace (f ⁻¹' {a})) {p q : M} :
    ∀ (N : ℕ) (B : BlockConfig I f a b ℓ), B.zerosCard p q = N → p ∈ B.lowerIndexCriticalPoints →
      q ∈ B.upperIndexCriticalPoints → B.pairTransverse p q → B.count p q = 0 →
      ∃ B' : BlockConfig I f a b ℓ, B'.crit = B.crit ∧ B'.pairTransverse p q ∧
        B'.zerosCard p q = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro B hN hp hq htr hcount
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · exact ⟨B, rfl, htr, hN⟩
  obtain ⟨B', hcrit, htr', hcount', hcard⟩ := B.whitney_pair_removal h6 hf hℓ (by omega) hp
    hq htr (by rw [hcount, hN]; exact hpos) (B.simplyConnected_level hf hℓ (by omega) hV)
    (fun _ => B.simplyConnected_level_diff_rightSphere hf hℓ (by omega) hV hp) (by omega)
  obtain ⟨B'', h1, h2, h3⟩ := ih _ (by omega) B' rfl
    (by rw [B.lowerIndexCriticalPoints_eq_of_crit_eq hcrit]; exact hp)
    (by rw [B.upperIndexCriticalPoints_eq_of_crit_eq hcrit]; exact hq) htr' (hcount'.trans hcount)
  exact ⟨B'', h1.trans hcrit, h2, h3⟩

omit [SigmaCompactSpace M] in
/-- **Spheres without common zeros are disjoint**: if the number of intersection points of the belt
sphere of `p` with the attaching sphere of `q` is zero, the two spheres are disjoint. -/
theorem disjoint_of_zerosCard_eq_zero (hf : MorseStrip I f a b) (B : BlockConfig I f a b ℓ)
    {p q : M} (hp : p ∈ B.lowerIndexCriticalPoints) (hq : q ∈ B.upperIndexCriticalPoints)
    (htr : B.pairTransverse p q) (h0 : B.zerosCard p q = 0) :
    Disjoint (B.D.rightSphere p (B.mem_lowerIndexCriticalPoints.1 hp).1 B.ε B.c)
      (B.D.leftSphere q (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c) := by
  have hfin := B.sardZeros_finite hf hp hq htr
  have hpc := (B.mem_lowerIndexCriticalPoints.1 hp).1
  have hqc := (B.mem_upperIndexCriticalPoints.1 hq).1
  have hempty : B.D.sardZeros p hqc B.ε B.c hpc = ∅ := by
    rw [BlockConfig.zerosCard, dite_eq_left hpc, dite_eq_left hqc] at h0
    exact (Set.ncard_eq_zero hfin).1 h0
  have hε := B.hε
  have hRp : 2 * B.ε < (B.D.chart p hpc).R ^ 2 := by
    have h1 := (B.D.hrm p hpc).2
    have h2 : B.D.rm p hpc ^ 2 ≤ (B.D.chart p hpc).R ^ 2 :=
      pow_le_pow_left₀ (B.D.rm_pos p hpc).le h1 2
    linarith [B.hrm p hpc]
  rw [Set.disjoint_right]
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ hzR
  obtain ⟨hw0, hsp⟩ := (B.D.chart q hqc).sphereParam_of_mem hε hy
  set w := (EuclideanSpace.equiv (Fin (B.D.chart q hqc).k) ℝ) (negPart (B.D.chart q hqc).hk y)
    with hw
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hsp' : (B.D.chart q hqc).sphereParam B.ε (‖w‖⁻¹ • w) = y := by
    rw [(B.D.chart q hqc).sphereParam_smul B.ε (inv_pos.2 hn) hw0, hsp]
  have hland : B.D.landing p hqc B.ε B.c B.ε (‖w‖⁻¹ • w) =
      B.D.flow (B.c - (f p + B.ε)) (B.D.flow (f q - B.ε - B.c) ((B.D.chart q hqc).χ y)) := by
    simp only [GradientLikeStrip.landing]
    rw [hsp']
  rw [B.D.mem_rightSphere_iff] at hzR
  obtain ⟨yp, hyp, hypz⟩ := hzR
  have hypR : morseNorm n yp < (B.D.chart p hpc).R := by
    have h1 := (B.D.chart p hpc).morseNorm_sq_of_mem_rightModelSphere hyp
    exact lt_of_pow_lt_pow_left₀ 2 (B.D.chart p hpc).R_pos.le (by rw [h1]; exact hRp)
  have hmem : ‖w‖⁻¹ • w ∈ B.D.sardZeros p hqc B.ε B.c hpc := by
    refine (⟨⟨smul_ne_zero (inv_ne_zero hn.ne') hw0, ?_⟩, norm_smul_inv_norm hw0, ?_⟩ :
      ‖w‖⁻¹ • w ∈ B.D.sardDom p hqc B.ε B.c B.ε hpc ∧ ‖‖w‖⁻¹ • w‖ = 1 ∧
        B.D.sardMap p hqc B.ε B.c B.ε hpc (‖w‖⁻¹ • w) = 0)
    · change B.D.landing p hqc B.ε B.c B.ε (‖w‖⁻¹ • w) ∈
          (B.D.chart p hpc).χ '' {y | morseNorm n y < (B.D.chart p hpc).R}
      rw [hland, ← hypz]
      exact ⟨yp, hypR, rfl⟩
    · change Morse.Strip.Foundations.scaledNegativePart (B.D.chart p hpc).hk
          ((B.D.chart p hpc).χ.symm (B.D.landing p hqc B.ε B.c B.ε (‖w‖⁻¹ • w))) = 0
      rw [hland, ← hypz, (B.D.chart p hpc).χ.left_inv ((B.D.chart p hpc).hsrc yp hypR.le)]
      simp [Morse.Strip.Foundations.scaledNegativePart, hyp.1]
  rw [hempty] at hmem
  exact hmem

/-- **Raising a critical point.** If the attaching sphere of the only point `q` of index `ℓ + 1`
does not meet the belt sphere of the point `p` of index `ℓ`, then `p` can be raised to the level of
`q`; the other critical values do not change. -/
theorem exists_raise (hf : MorseStrip I f a b) (B : BlockConfig I f a b ℓ) {p q : M}
    (hp : p ∈ B.lowerIndexCriticalPoints) (hQ : B.upperIndexCriticalPoints = {q})
    (hhigh : ∀ x ∈ B.crit, morseIndex I f x ≤ ℓ + 1)
    (htr : B.pairTransverse p q) (h0 : B.zerosCard p q = 0) :
    ∃ g : M → ℝ, ModifiedWithin f a b g ∧ MorseStrip I g a b ∧ sameCritIn I f g a b ∧
      g p = B.β ∧ (∀ x ∈ B.crit, x ≠ p → g x = f x) ∧
      ∃ D' : GradientLikeStrip I g a b B.crit, ∃ ε : ℝ, 0 < ε ∧
        ∀ x hx, (D'.chart x hx).r₀ ^ 2 < 2 * ε ∧ 8 * ε < D'.rm x hx ^ 2 := by
  have hq : q ∈ B.upperIndexCriticalPoints := hQ ▸ Finset.mem_singleton_self q
  obtain ⟨hpc, hpi⟩ := B.mem_lowerIndexCriticalPoints.1 hp
  obtain ⟨hqc, hqi⟩ := B.mem_upperIndexCriticalPoints.1 hq
  have hfp : f p = B.α := B.hP p hpc hpi
  have hfq : f q = B.β := B.hQ q hqc hqi
  have h1 := B.haα
  have h2 := B.hαc
  have h3 := B.hcβ
  have h4 := B.hβb
  have h5 := B.hε
  obtain ⟨ρ, hρ, hnoc⟩ := GradientLikeStrip.exists_noCommon_of_disjoint hf.smooth B.D hpc hqc B.hε
    (scale B) (by rw [hfp]; exact h2) (by rw [hfq]; exact h3) (by rw [hfp, hfq]; exact B.hlev)
    (disjoint_of_zerosCard_eq_zero hf B hp hq htr h0)
  obtain ⟨g, hmod, hg, hsame, hgS, hgn, D', -, -, ε', hε', -, hεr', -⟩ :=
    exists_vertical_move I hf B.hcrit B.D B.hε (scale B) {p}
      (fun x hx => by rw [Finset.mem_singleton.1 hx]; exact hpc) (s₀ := B.α) (t := B.β)
      (u := (a + B.α) / 2) (v := (B.β + b) / 2)
      (fun x hx => by rw [Finset.mem_singleton.1 hx]; exact hfp) (by linarith) (by linarith)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (fun x hx _ => by
        rcases levels B hx with h | h | h
        · exact Or.inl h.2
        · exact Or.inr h.2
        · exact absurd (hhigh x hx) (by omega))
      (fun _ _ => ρ / 2) (fun _ _ => by linarith) (fun x hx y hy hxS hyS hyβ => by
        obtain rfl := Finset.mem_singleton.1 hxS
        have hyq : y ∈ B.upperIndexCriticalPoints := by
          classical
          rw [← filter_upper B]
          exact Finset.mem_filter.2 ⟨hy, hyβ⟩
        rw [hQ] at hyq
        obtain rfl := Finset.mem_singleton.1 hyq
        exact hnoc _ _ (by linarith) (by linarith))
  exact ⟨g, hmod.mono (by linarith) (by linarith), hg, hsame, hgS p (Finset.mem_singleton_self p),
    fun x hx hxp => hgn x hx (by rwa [Finset.mem_singleton]), D', ε', hε', hεr'⟩

/-- **Lowering a critical point.** If no critical value lies in `[c, f q)`, then `q` can be lowered
to a level in `(c, f q)`, and there is a regular level `d < f q` that separates `q` from the other
critical points above `c`. The field is only rescaled. -/
theorem exists_lowering (hf : MorseStrip I f a b) {crit : Finset M}
    (hcrit : ∀ x, x ∈ crit ↔ f x ∈ Ioo a b ∧ IsCriticalPointAt I f x)
    (D : GradientLikeStrip I f a b crit) {ε : ℝ} (hε : 0 < ε)
    (hεr : ∀ x hx, (D.chart x hx).r₀ ^ 2 < 2 * ε ∧ 8 * ε < D.rm x hx ^ 2) {q : M} (hq : q ∈ crit)
    {c : ℝ} (hac : a < c) (hcq : c < f q) (hlev : ∀ x ∈ crit, f x < c ∨ f q ≤ f x) :
    ∃ g : M → ℝ, ∃ d, ModifiedWithin f c b g ∧ MorseStrip I g a b ∧ sameCritIn I f g a b ∧
      c < g q ∧ g q < d ∧ d < f q ∧ (∀ x ∈ crit, x ≠ q → g x = f x) ∧
      (∀ x, g x = d → ¬ IsCriticalPointAt I g x) ∧
      ∃ D' : GradientLikeStrip I g a b crit, D'.isRescaleOf D ∧
        (∀ x hx, (D'.chart x hx).χ = (D.chart x hx).χ ∧ (D'.chart x hx).k = (D.chart x hx).k ∧
          (D'.chart x hx).r₀ ≤ (D.chart x hx).r₀) ∧
        ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε ∧
          ∀ x hx, (D'.chart x hx).r₀ ^ 2 < 2 * ε' ∧ 8 * ε' < D'.rm x hx ^ 2 := by
  classical
  have hqb : f q < b := ((hcrit q).1 hq).1.2
  obtain ⟨δ, hδ, hδle⟩ := exists_scale (crit.filter fun x => f x ≠ f q) f (f q)
    fun x hx => (Finset.mem_filter.1 hx).2
  set v := f q + min (δ / 2) ((b - f q) / 2) with hv
  have hv0 : 0 < min (δ / 2) ((b - f q) / 2) := lt_min (by linarith) (by linarith)
  have hv1 : v ≤ f q + δ / 2 := by linarith [min_le_left (δ / 2) ((b - f q) / 2)]
  have hv2 : v < b := by linarith [min_le_right (δ / 2) ((b - f q) / 2)]
  obtain ⟨g, hmod, hg, hsame, hgS, hgn, D', hresc, hch, ε', hε', hεε', hεr', -⟩ :=
    exists_vertical_move I hf hcrit D hε hεr {q}
      (fun x hx => by rw [Finset.mem_singleton.1 hx]; exact hq) (s₀ := f q) (t := (c + f q) / 2)
      (u := c) (v := v) (fun x hx => by rw [Finset.mem_singleton.1 hx]) hac hv2
      ⟨hcq, by linarith⟩ ⟨by linarith, by linarith⟩
      (fun x hx hxI => by
        by_contra hcon
        have hne : f x ≠ f q := fun h => hcon (Or.inl h)
        have h1 := hδle x (Finset.mem_filter.2 ⟨hx, hne⟩)
        rcases hlev x hx with h | h
        · exact absurd hxI.1 (not_le.2 h)
        · rw [abs_of_nonneg (by linarith)] at h1
          linarith [hxI.2])
      (fun _ _ => 1) (fun _ _ => one_pos) (fun x hx y hy _ _ hy' => by
        rcases hlev y hy with h | h <;> linarith)
  have hgq : g q = (c + f q) / 2 := hgS q (Finset.mem_singleton_self q)
  have hgn' : ∀ x ∈ crit, x ≠ q → g x = f x := fun x hx hxq =>
    hgn x hx (by rwa [Finset.mem_singleton])
  refine ⟨g, (g q + f q) / 2, hmod.mono le_rfl hv2.le, hg, hsame, by linarith, by linarith,
    by linarith, hgn', fun x hx hc => ?_, D', hresc, hch, ε', hε', hεε', hεr'⟩
  have hxI : g x ∈ Ioo a b := by rw [hx]; exact ⟨by linarith, by linarith⟩
  have hxc : x ∈ crit := by
    rw [hcrit]
    exact (crit_iff_of_modified (hmod.mono hac.le hv2.le) hsame x).1 ⟨hxI, hc⟩
  by_cases hxq : x = q
  · rw [hxq] at hx
    linarith
  · rw [hgn' x hxc hxq] at hx
    rcases hlev x hxc with h | h <;> linarith

/-- **Separation.** Let the strip `W = f⁻¹[a, b]` of a manifold of dimension `n ≥ ℓ + 4`, `ℓ ≥ 2`,
have the simply connected lower end `A = f⁻¹(a)`, and let all critical points have the index `ℓ`,
except for one point `q` of index `ℓ + 1`. If `H_{ℓ+1}(W, A)` contains a nonzero element, then there
are a modification `g` of `f` inside the strip, with the same critical points, and a regular level
`d` such that `q` is the only critical point of `g` between the levels `a` and `d`. Moreover, all
classes in `H_{ℓ+1}(W, A)` come from `H_{ℓ+1}(g⁻¹[a, d], A)`. -/
theorem exists_separation (h6 : 6 ≤ n) (hf : MorseStrip I f a b) (hℓ : 2 ≤ ℓ) (hℓn : ℓ + 4 ≤ n)
    {W A : Set M} (hW : f ⁻¹' Icc a b = W) (hA : f ⁻¹' {a} = A) (hV : SimplyConnectedSpace A)
    {q : M} (hq : f q ∈ Ioo a b) (hqc : IsCriticalPointAt I f q) (hqi : morseIndex I f q = ℓ + 1)
    (hrest : ∀ x, f x ∈ Ioo a b → IsCriticalPointAt I f x → x ≠ q → morseIndex I f x = ℓ)
    {z : relativeHomologyPair W A (ℓ + 1)} (hz : z ≠ 0) :
    ∃ g : M → ℝ, ∃ d, ModifiedWithin f a b g ∧ MorseStrip I g a b ∧ sameCritIn I f g a b ∧
      d ∈ Ioo a b ∧ (∀ x, g x = d → ¬ IsCriticalPointAt I g x) ∧
      (∀ x, g x ∈ Ioo a d ∧ IsCriticalPointAt I g x ↔ x = q) ∧
      ∃ h : g ⁻¹' Icc a d ⊆ W, ∀ y : relativeHomologyPair W A (ℓ + 1),
        ∃ y' : relativeHomologyPair (g ⁻¹' Icc a d) A (ℓ + 1),
          inclPair h (subset_refl A) (ℓ + 1) y' = y := by
  classical
  obtain ⟨crit, hcrit⟩ := exists_crit hf
  obtain ⟨N, hN⟩ : ∃ N, (crit.filter fun x => morseIndex I f x = ℓ).card = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing f b W crit with
  | _ N ih =>
  by_cases hne : ∃ p, p ∈ crit.filter fun x => morseIndex I f x = ℓ
  swap
  · -- There is only the point `q`.
    have hall : ∀ x, f x ∈ Ioo a b → IsCriticalPointAt I f x → x = q := by
      intro x hx hxc
      by_contra hxq
      exact hne ⟨x, Finset.mem_filter.2 ⟨(hcrit x).2 ⟨hx, hxc⟩, hrest x hx hxc hxq⟩⟩
    obtain ⟨d, hqd, hdb⟩ := exists_between hq.2
    have had : a < d := hq.1.trans hqd
    have hreg : ∀ x, f x = d → ¬ IsCriticalPointAt I f x := by
      intro x hx hxc
      have := hall x (by rw [hx]; exact ⟨had, hdb⟩) hxc
      rw [this] at hx
      linarith
    subst hW hA
    have hsub : f ⁻¹' Icc a d ⊆ f ⁻¹' Icc a b := preimage_mono (Icc_subset_Icc_right hdb.le)
    refine ⟨f, d, ModifiedWithin.refl f a b, hf, sameCritIn.refl I f a b, ⟨had, hdb⟩, hreg,
      fun x => ⟨fun h => hall x ⟨h.1.1, h.1.2.trans hdb⟩ h.2, ?_⟩, hsub, fun y => ?_⟩
    · rintro rfl
      exact ⟨⟨hq.1, hqd⟩, hqc⟩
    · refine exists_inclPair_of_isZero ?_ hsub (isZero_relativeHomologyPair hf had.le hdb hreg _
        fun x hx hxc => ?_) y
      · rintro x rfl
        exact ⟨le_rfl, had.le⟩
      · have := hall x ⟨had.trans hx.1, hx.2⟩ hxc
        rw [this] at hx
        exact absurd hx.1 (not_lt.2 hqd.le)
  · obtain ⟨p, hp⟩ := hne
    obtain ⟨hpc, hpi⟩ := Finset.mem_filter.1 hp
    -- Put the points of each index on one level.
    obtain ⟨f₁, hmod₁, hf₁, hsame₁, ⟨B₀⟩⟩ := exists_blockConfig I hf (ℓ := ℓ) fun x hx hxc => by
      by_cases hxq : x = q
      · rw [hxq, hqi]; omega
      · rw [hrest x hx hxc hxq]
    obtain ⟨B, -, htr, -⟩ := B₀.exists_transverse hf₁
    have hBc : ∀ x, x ∈ B.crit ↔ x ∈ crit := fun x => by
      rw [B.hcrit, crit_iff_of_modified hmod₁ hsame₁, hcrit]
    have hidx₁ : ∀ x ∈ crit, morseIndex I f₁ x = morseIndex I f x := fun x hx =>
      hsame₁.2 x ((hcrit x).1 hx).1 ((hcrit x).1 hx).2
    have hqcrit : q ∈ crit := (hcrit q).2 ⟨hq, hqc⟩
    have hrest' : ∀ x ∈ crit, x ≠ q → morseIndex I f x = ℓ := fun x hx hxq =>
      hrest x ((hcrit x).1 hx).1 ((hcrit x).1 hx).2 hxq
    have hle : ∀ x ∈ B.crit, morseIndex I f₁ x ≤ ℓ + 1 := by
      intro x hx
      rw [hBc] at hx
      rw [hidx₁ x hx]
      by_cases hxq : x = q
      · rw [hxq, hqi]
      · rw [hrest' x hx hxq]; omega
    have hQ : B.upperIndexCriticalPoints = {q} := by
      ext x
      rw [B.mem_upperIndexCriticalPoints, hBc, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hxi⟩
        by_contra hxq
        rw [hidx₁ x hx, hrest' x hx hxq] at hxi
        omega
      · rintro rfl
        exact ⟨hqcrit, by rw [hidx₁ x hqcrit, hqi]⟩
    have hpB : p ∈ B.lowerIndexCriticalPoints :=
      B.mem_lowerIndexCriticalPoints.2 ⟨(hBc p).2 hpc, by rw [hidx₁ p hpc, hpi]⟩
    have hqB : q ∈ B.upperIndexCriticalPoints := hQ ▸ Finset.mem_singleton_self q
    have hpq : p ≠ q := by
      rintro rfl
      omega
    have hW₁ : f₁ ⁻¹' Icc a b = W := hmod₁.preimage_Icc.trans hW
    have hA₁ : f₁ ⁻¹' {a} = A := hmod₁.preimage_singleton_left.trans hA
    have hcount : B.count p q = 0 := by
      subst hW₁ hA₁
      exact count_eq_zero_of_ne_zero hf₁ B htr hℓ hQ hle hz hpB
    -- Remove the intersections with the belt sphere of `p`, and raise `p`.
    obtain ⟨B', hcrit', htr', hzero⟩ := exists_zerosCard_eq_zero h6 hf₁ hℓ hℓn (hA₁ ▸ hV) _ B rfl
      hpB hqB (htr p hpB q hqB) hcount
    have hP' := B.lowerIndexCriticalPoints_eq_of_crit_eq hcrit'
    have hQ' := B.upperIndexCriticalPoints_eq_of_crit_eq hcrit'
    obtain ⟨f₂, hmod₂, hf₂, hsame₂, hf₂p, hf₂n, D, ε, hε, hεr⟩ := exists_raise hf₁ B'
      (hP' ▸ hpB) (hQ'.trans hQ) (by rw [hcrit']; exact hle) htr' hzero
    have hcrit₂ : ∀ x, x ∈ B'.crit ↔ f₂ x ∈ Ioo a b ∧ IsCriticalPointAt I f₂ x := fun x => by
      rw [B'.hcrit, crit_iff_of_modified hmod₂ hsame₂]
    have hB'c : ∀ x, x ∈ B'.crit ↔ x ∈ crit := fun x => by rw [hcrit', hBc]
    have hf₂q : f₂ q = B'.β := by
      rw [hf₂n q ((hB'c q).2 hqcrit) hpq.symm]
      exact B'.hQ q ((hB'c q).2 hqcrit) (by rw [hidx₁ q hqcrit, hqi])
    have hαβ : B'.α < B'.β := by linarith [B'.hαc, B'.hcβ, B'.hε]
    -- Lower `q`.
    obtain ⟨f₃, d, hmod₃, hf₃, hsame₃, hcq, hqd, hdβ, hf₃n, hreg, -⟩ := exists_lowering hf₂ hcrit₂ D
      hε hεr ((hB'c q).2 hqcrit) (c := (B'.α + B'.β) / 2) (by linarith [B'.haα])
      (by rw [hf₂q]; linarith) fun x hx => by
        by_cases hxq : x = q
        · exact Or.inr (by rw [hxq])
        by_cases hxp : x = p
        · exact Or.inr (by rw [hxp, hf₂p, hf₂q])
        · left
          rw [hf₂n x hx hxp, B'.hP x hx (by
            rw [hidx₁ x ((hB'c x).1 hx), hrest' x ((hB'c x).1 hx) hxq])]
          linarith
    have hac : a ≤ (B'.α + B'.β) / 2 := by linarith [B'.haα]
    have hmod₁₂ := hmod₁.trans hmod₂
    have hsame₁₂ := hsame₁.trans hmod₁ hsame₂
    have hmod := hmod₁₂.trans (hmod₃.mono hac le_rfl)
    have hsame := hsame₁₂.trans hmod₁₂ hsame₃
    have had : a < d := by linarith
    have hdb : d < b := by rw [hf₂q] at hdβ; linarith [B'.hβb]
    have hcrit₃ : ∀ x, f₃ x ∈ Ioo a b → IsCriticalPointAt I f₃ x →
        x ∈ crit ∧ morseIndex I f₃ x = morseIndex I f x := fun x hx hxc =>
      ⟨(hcrit x).2 ((crit_iff_of_modified hmod hsame x).1 ⟨hx, hxc⟩),
        (hsame.crit_of hmod hx hxc).2.2⟩
    have hf₃' : MorseStrip I f₃ a d := hf₃.substrip le_rfl had hdb.le fun x hx => by
      rcases hx with h | h
      · exact hf₃.regular x (Or.inl h)
      · exact hreg x h
    have hW₃ : f₃ ⁻¹' Icc a b = W := hmod.preimage_Icc.trans hW
    have hA₃ : f₃ ⁻¹' {a} = A := hmod.preimage_singleton_left.trans hA
    have hsub : f₃ ⁻¹' Icc a d ⊆ W := by
      rw [← hW₃]; exact preimage_mono (Icc_subset_Icc_right hdb.le)
    have hAsub : A ⊆ f₃ ⁻¹' Icc a d := by
      rw [← hA₃]
      rintro x rfl
      exact ⟨le_rfl, had.le⟩
    have hsurj : ∀ y : relativeHomologyPair W A (ℓ + 1),
        ∃ y' : relativeHomologyPair (f₃ ⁻¹' Icc a d) A (ℓ + 1),
          inclPair hsub (subset_refl A) (ℓ + 1) y' = y := by
      refine exists_inclPair_of_isZero hAsub hsub ?_
      have := isZero_relativeHomologyPair hf₃ had.le hdb hreg (ℓ + 1) fun x hx hxc => by
        obtain ⟨h1, h2⟩ := hcrit₃ x ⟨had.trans hx.1, hx.2⟩ hxc
        have hxq : x ≠ q := by
          rintro rfl
          linarith [hx.1]
        rw [h2, hrest' x h1 hxq]
        omega
      rwa [hW₃] at this
    obtain ⟨z', hz'⟩ := hsurj z
    have hz'0 : z' ≠ 0 := by
      rintro rfl
      exact hz (by rw [← hz', map_zero])
    have hq₃ : f₃ q ∈ Ioo a b ∧ IsCriticalPointAt I f₃ q :=
      (crit_iff_of_modified hmod hsame q).2 ⟨hq, hqc⟩
    obtain ⟨crit₃, hcrit₃'⟩ := exists_crit hf₃'
    have hsub₃ : ∀ x ∈ crit₃, x ∈ crit ∧ morseIndex I f₃ x = morseIndex I f x := fun x hx => by
      obtain ⟨h1, h2⟩ := (hcrit₃' x).1 hx
      exact hcrit₃ x ⟨h1.1, h1.2.trans hdb⟩ h2
    obtain ⟨g, d', hgmod, hg, hgsame, hd', hregd', hgcrit, hgsub, hgsurj⟩ := ih _ (by
        rw [← hN]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun h => ?_⟩)
        · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
          obtain ⟨h3, h4⟩ := hsub₃ x h1
          exact Finset.mem_filter.2 ⟨h3, h4 ▸ h2⟩
        · rw [← h] at hp
          have h1 := ((hcrit₃' p).1 (Finset.mem_filter.1 hp).1).1.2
          rw [hf₃n p ((hB'c p).2 hpc) hpq, hf₂p] at h1
          rw [hf₂q] at hdβ
          linarith)
      hf₃' rfl hA₃ ⟨hq₃.1.1, hqd⟩ hq₃.2 (by rw [hsame.2 q hq hqc, hqi])
      (fun x hx hxc hxq => by
        obtain ⟨h1, h2⟩ := hcrit₃ x ⟨hx.1, hx.2.trans hdb⟩ hxc
        rw [h2, hrest' x h1 hxq]) hz'0 crit₃ hcrit₃' rfl
    obtain ⟨h1, h2, h3⟩ := morseStrip_extend hf₃ ⟨had, hdb⟩ hreg hgmod hg hgsame
    refine ⟨g, d', hmod.trans h1, h2, hsame.trans hmod h3, ⟨hd'.1, hd'.2.trans hdb⟩, hregd',
      hgcrit, hgsub.trans hsub, fun y => ?_⟩
    obtain ⟨y₁, hy₁⟩ := hsurj y
    obtain ⟨y₂, hy₂⟩ := hgsurj y₁
    exact ⟨y₂, by rw [← hy₁, ← hy₂, inclPair_inclPair]⟩

end TopComb.LowestHandles
