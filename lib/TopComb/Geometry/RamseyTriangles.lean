module

public import TopComb.Geometry.RamseyTriangleAngles
public import TopComb.Geometry.RamseyTriangleSphere
public import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Tactic

/-!
# Monochromatic or rainbow triangles in three dimensions

Theorem 1.1 of *Monochromatic or rainbow triangles in three dimensions*
(Hexagon 2611.01120). A coloring avoiding both outcomes would force two colors to
alternate along an odd closed walk. Thus a monochromatic side propagates first on
its sphere, then throughout space. No regularity assumption on the coloring is needed.
-/

@[expose] public section
noncomputable section
namespace TopComb.RamseyTriangle
open Real
open scoped RealInnerProductSpace

variable {a b c : ℝ} {κ : Type*}

private structure Frame where
  O : Space
  i : Space
  j : Space
  hi : ‖i‖ = 1
  hj : ‖j‖ = 1
  hij : ⟪i,j⟫ = 0

private def Frame.vec (f : Frame) (r θ : ℝ) := (r*cos θ) • f.i + (r*sin θ) • f.j
private def Frame.pt (f : Frame) (r θ : ℝ) := f.O + f.vec r θ
private def Frame.Pole (f : Frame) (t : ℝ) (A : Space) :=
  ‖A-f.O‖^2 = t^2 ∧ ⟪A-f.O,f.i⟫ = 0 ∧ ⟪A-f.O,f.j⟫ = 0

private theorem Frame.norm_vec (f : Frame) (r θ : ℝ) : ‖f.vec r θ‖^2 = r^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [vec, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm f.i f.j, f.hij, real_inner_self_eq_norm_sq f.i,
    real_inner_self_eq_norm_sq f.j, f.hi, f.hj]
  linear_combination r^2 * sin_sq_add_cos_sq θ

private theorem Frame.dist_pole (f : Frame) {t r : ℝ} {A : Space}
    (h : f.Pole t A) (hr : r^2+t^2 = a^2) (ha : 0 < a) (θ : ℝ) : dist A (f.pt r θ) = a := by
  apply (sq_eq_sq₀ dist_nonneg ha.le).mp
  rw [dist_eq_norm, pt, ← sub_sub, norm_sub_sq_real, h.1, f.norm_vec]
  simp only [vec, inner_add_right, real_inner_smul_right, h.2.1, h.2.2]
  linarith

private theorem Frame.chord (f : Frame) {r s α : ℝ}
    (he : r^2+s^2-2*r*s*cos α = c^2) (hc : 0 < c) (θ : ℝ) :
    dist (f.pt r θ) (f.pt s (θ+α)) = c := by
  apply (sq_eq_sq₀ dist_nonneg hc.le).mp
  rw [pt, pt, dist_add_left, dist_eq_norm, norm_sub_sq_real, f.norm_vec, f.norm_vec]
  have e : cos α = cos (θ+α)*cos θ + sin (θ+α)*sin θ := by
    rw [← cos_sub, add_sub_cancel_left]
  simp only [vec, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm f.i f.j, f.hij, real_inner_self_eq_norm_sq f.i,
    real_inner_self_eq_norm_sq f.j, f.hi, f.hj]
  rw [e] at he
  linarith

private theorem frame_of_step (p : Steps a b c) {A B X : Space}
    (hA : dist A X = a) (hB : dist B X = a) (hAB : dist A B = 2*p.t) :
    ∃ f : Frame, f.Pole p.t A ∧ f.Pole p.t B ∧ f.pt p.r 0 = X := by
  let D := (1/2 : ℝ) • (A-B)
  let O := A-D
  let R := X-O
  have da : A-O = D := by unfold O; abel
  have db : B-O = -D := by unfold O D; module
  have hd : ‖D‖ = p.t := by
    rw [dist_eq_norm] at hAB
    unfold D
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hAB]
    ring
  have ha : ‖D-R‖^2 = a^2 := by
    rw [← hA, dist_eq_norm, show A-X = D-R by unfold R O; abel]
  rw [norm_sub_sq_real, hd] at ha
  have hb : ‖-D-R‖^2 = a^2 := by
    rw [← hB, dist_eq_norm, show B-X = -D-R by unfold R; rw [← db]; abel]
  rw [norm_sub_sq_real, norm_neg, hd, inner_neg_left] at hb
  have dr : ⟪D,R⟫ = 0 := by linarith
  have hr : ‖R‖ = p.r := (sq_eq_sq₀ (norm_nonneg _) p.hr.le).mp (by linarith [p.ra])
  let i := p.r⁻¹ • R
  have hi : ‖i‖ = 1 := by
    unfold i
    rw [norm_smul, hr, Real.norm_of_nonneg (inv_nonneg.mpr p.hr.le), inv_mul_cancel₀ p.hr.ne']
  have di : ⟪D,i⟫ = 0 := by rw [show i = p.r⁻¹ • R from rfl, real_inner_smul_right, dr, mul_zero]
  obtain ⟨j,hj,dj,ij⟩ := exists_perp D i
  refine ⟨⟨O,i,j,hi,hj,ij⟩, ?_, ?_, ?_⟩
  · simp [Frame.Pole, da, hd, di, dj]
  · simp [Frame.Pole, db, hd, inner_neg_left, di, dj]
  · simp only [Frame.pt, Frame.vec, cos_zero, sin_zero, mul_one, mul_zero, zero_smul,
      add_zero, i, smul_inv_smul₀ p.hr.ne', R, add_sub_cancel]

/-- The three colors agree or they are pairwise distinct. -/
def Good (x y z : κ) := (x = y ∧ x = z) ∨ (x ≠ y ∧ x ≠ z ∧ y ≠ z)

private def Avoid (χ : Space → κ) (a b c : ℝ) :=
  ∀ A X Y, dist A X = a → dist A Y = b → dist X Y = c → ¬ Good (χ A) (χ X) (χ Y)

variable {χ : Space → κ}

private theorem Avoid.rotate (h : Avoid χ a b c) : Avoid χ b c a := by
  intro Y A X h₁ h₂ h₃
  have hn := h A X Y h₃ ((dist_comm _ _).trans h₁) ((dist_comm _ _).trans h₂)
  unfold Good at *
  grind

private def Flips (u v x y : κ) := (x = u → y = v) ∧ (x = v → y = u)

private theorem Avoid.edge (h : Avoid χ a b c) {A B X Y : Space} (hne : χ A ≠ χ B)
    (hAX : dist A X = a) (hAY : dist A Y = b) (hBX : dist B X = a) (hBY : dist B Y = b)
    (hXY : dist X Y = c) : Flips (χ A) (χ B) (χ X) (χ Y) := by
  have ha := h A X Y hAX hAY hXY
  have hb := h B X Y hBX hBY hXY
  unfold Good at ha hb
  unfold Flips
  grind

private theorem Flips.three {u v x y z w : κ} (h₁ : Flips u v x y) (h₂ : Flips u v y z)
    (h₃ : Flips u v z w) : Flips u v x w :=
  ⟨h₃.1 ∘ h₂.2 ∘ h₁.1, h₃.2 ∘ h₂.1 ∘ h₁.2⟩

private theorem odd_walk {u v : κ} (g : ℝ → κ) (δ : ℝ)
    (step : ∀ θ, Flips u v (g θ) (g (θ+δ))) (n : ℕ) :
    Flips u v (g 0) (g ((2*(n:ℝ)+1)*δ)) := by
  induction n with
  | zero => simpa using step 0
  | succ n ih =>
    rw [show (2*((n+1 : ℕ):ℝ)+1)*δ = (2*(n:ℝ)+1)*δ+δ+δ by push_cast; ring]
    exact ih.three (step _) (step _)

private theorem Avoid.poles (h : Avoid χ a b c) (p : Steps a b c) {A B X : Space}
    (hA : dist A X = a) (hB : dist B X = a) (hAB : dist A B = 2*p.t)
    (hX : χ A = χ X) : χ B = χ X := by
  by_contra hn
  have hne : χ A ≠ χ B := fun he => hn (he.symm.trans hX)
  obtain ⟨f,hf,hg,hstart⟩ := frame_of_step p hA hB hAB
  have ha := (mul_pos (by norm_num : (0:ℝ) < 2) p.ht).trans p.ha
  have hb := (mul_pos (by norm_num : (0:ℝ) < 2) p.ht).trans p.hb
  have hc := (mul_pos (by norm_num : (0:ℝ) < 2) p.ht).trans p.hc
  let g (θ : ℝ) := χ (f.pt p.r θ)
  have flip (θ : ℝ) : Flips (χ A) (χ B) (g θ) (g (θ+(p.α+p.β+p.γ))) := by
    unfold g
    rw [← add_assoc, ← add_assoc]
    exact (h.edge hne (f.dist_pole hf p.ra ha _) (f.dist_pole hf p.sb hb _)
      (f.dist_pole hg p.ra ha _) (f.dist_pole hg p.sb hb _) (f.chord p.ab hc θ)).three
      (h.rotate.edge hne (f.dist_pole hf p.sb hb _) (f.dist_pole hf p.uc hc _)
        (f.dist_pole hg p.sb hb _) (f.dist_pole hg p.uc hc _) (f.chord p.bc ha _))
      (h.rotate.rotate.edge hne (f.dist_pole hf p.uc hc _) (f.dist_pole hf p.ra ha _)
        (f.dist_pole hg p.uc hc _) (f.dist_pole hg p.ra ha _) (f.chord p.ca hb _))
  have hg0 : g 0 = χ X := congrArg χ hstart
  have he := (odd_walk g _ flip p.n).1 (hg0.trans hX.symm)
  have hp : g ((p.k : ℝ)*(2*π)) = g 0 := by
    unfold g Frame.pt Frame.vec
    rw [← zero_add ((p.k : ℝ)*(2*π)), cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  rw [p.period, hp, hg0] at he
  exact hn he.symm

private theorem Avoid.constant (h : Avoid χ a b c) (p : Steps a b c) {A X : Space}
    (hA : dist A X = a) (hX : χ A = χ X) (Y : Space) : χ Y = χ X := by
  let T (u : Space) := χ u = χ X ∧ ∃ v, dist v u = a ∧ χ v = χ u
  have step (u v : Space) (huv : dist u v = a) (hu : T u) : T v := by
    obtain ⟨huX,w,hw,hwu⟩ := hu
    have hvu : χ v = χ u := propagate_sphere u (by linarith [p.ht] : 0 < 2*p.t) p.ha
      (fun z => χ z = χ u) (fun _ hi _ hj hij => h.poles p hi hj hij) hw
      ((dist_comm _ _).trans huv) hwu
    exact ⟨hvu.trans huX, u, huv, hvu.symm⟩
  have ha := (mul_pos (by norm_num : (0:ℝ) < 2) p.ht).trans p.ha
  exact (propagate_space ha T step (x := X) ⟨rfl,A,hA,hX⟩ Y).1

private theorem copy (p : Steps a b c) :
    ∃ A X Y : Space, dist A X = a ∧ dist A Y = b ∧ dist X Y = c := by
  obtain ⟨i,hi,-,-⟩ := exists_perp 0 0
  obtain ⟨j,hj,ij,-⟩ := exists_perp i 0
  obtain ⟨w,hw,iw,jw⟩ := exists_perp i j
  let f : Frame := ⟨0,i,j,hi,hj,ij⟩
  have hp : f.Pole p.t (p.t • w) := by
    simp [Frame.Pole, f, norm_smul, hw, Real.norm_of_nonneg p.ht.le, real_inner_smul_left,
      real_inner_comm i w, real_inner_comm j w, iw, jw]
  exact ⟨_,_,_, f.dist_pole hp p.ra (by linarith [p.ht,p.ha]) 0,
    f.dist_pole hp p.sb (by linarith [p.ht,p.hb]) (0+p.α),
    f.chord p.ab (by linarith [p.ht,p.hc]) 0⟩

/-- **Monochromatic or rainbow triangles**, Theorem 1.1.
Given three positive lengths satisfying the strict triangle inequalities, every coloring
of Euclidean three-space admits a triangle of those side lengths whose vertices are all
the same color or all different colors. The color type is arbitrary. -/
theorem monochromatic_or_rainbow (χ : Space → κ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h₁ : a < b+c) (h₂ : b < c+a) (h₃ : c < a+b) :
    ∃ A X Y : Space, dist A X = a ∧ dist A Y = b ∧ dist X Y = c ∧ Good (χ A) (χ X) (χ Y) := by
  obtain ⟨p⟩ := exists_steps ha hb hc h₁ h₂ h₃
  obtain ⟨A,X,Y,hAX,hAY,hXY⟩ := copy p
  by_contra! hn
  have h : Avoid χ a b c := hn
  apply h A X Y hAX hAY hXY
  by_cases h₁ : χ A = χ X
  · exact .inl ⟨h₁,h₁.trans (h.constant p hAX h₁ Y).symm⟩
  by_cases h₂ : χ A = χ Y
  · exact .inl ⟨h₂.trans (h.rotate.constant p.rotate hAY h₂ X).symm,h₂⟩
  by_cases h₃ : χ X = χ Y
  · have he := h.rotate.rotate.constant p.rotate.rotate hXY h₃ A
    exact .inl ⟨he.trans h₃.symm,he⟩
  exact .inr ⟨h₁,h₂,h₃⟩

/-- The vertex form of Theorem 1.1. The three distance equalities give a congruent
copy of the prescribed noncollinear triple, with the indicated matching of vertices. -/
theorem congruent_monochromatic_or_rainbow (χ : Space → κ) {P Q R : Space}
    (hn : ¬ Collinear ℝ ({P,Q,R} : Set Space)) :
    ∃ A X Y : Space, dist A X = dist P Q ∧ dist A Y = dist P R ∧
      dist X Y = dist Q R ∧ Good (χ A) (χ X) (χ Y) := by
  have h₁ : dist P Q < dist P R + dist Q R := by
    rw [dist_comm Q R, dist_lt_dist_add_dist_iff]
    intro h
    apply hn
    rw [show ({P,Q,R} : Set Space) = {P,R,Q} by ext; simp; tauto]
    exact h.collinear
  have h₂ : dist P R < dist Q R + dist P Q := by
    rw [add_comm, dist_lt_dist_add_dist_iff]
    exact fun h => hn h.collinear
  have h₃ : dist Q R < dist P Q + dist P R := by
    rw [dist_comm P Q, dist_lt_dist_add_dist_iff]
    intro h
    apply hn
    rw [show ({P,Q,R} : Set Space) = {Q,P,R} by ext; simp; tauto]
    exact h.collinear
  exact monochromatic_or_rainbow χ (by linarith) (by linarith) (by linarith) h₁ h₂ h₃

/-! ### The two finite walks -/

private def Walk (R : Space → Space → Prop) (n : ℕ) (x y : Space) : Prop :=
  ∃ W : ℕ → Space, W 0 = x ∧ W n = y ∧ ∀ i < n, R (W i) (W (i + 1))

private theorem Walk.nil (R : Space → Space → Prop) (x : Space) : Walk R 0 x x :=
  ⟨fun _ => x, rfl, rfl, by simp⟩

private theorem Walk.snoc {R : Space → Space → Prop} {n : ℕ} {x y z : Space}
    (h : Walk R n x y) (hyz : R y z) : Walk R (n + 1) x z := by
  obtain ⟨W, hx, hy, hstep⟩ := h
  refine ⟨fun i => if i ≤ n then W i else z, by simp [hx], by simp, ?_⟩
  intro i hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hlt
  · simpa [hy] using hyz
  · simpa [hlt.le, Nat.succ_le_iff.mpr hlt] using hstep i hlt

/-- A matching of side lengths, allowing the three cyclic orders used in the walk. -/
def MatchesSides (a b c : ℝ) (P X Y : Space) : Prop :=
  (dist P X = a ∧ dist P Y = b ∧ dist X Y = c) ∨
  (dist P X = b ∧ dist P Y = c ∧ dist X Y = a) ∨
  (dist P X = c ∧ dist P Y = a ∧ dist X Y = b)

private theorem MatchesSides.unrotate {P X Y : Space} (h : MatchesSides b c a P X Y) :
    MatchesSides a b c P X Y := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inl h

private theorem Steps.closed_walk (p : Steps a b c) {A B X : Space}
    (hA : dist A X = a) (hB : dist B X = a) (hAB : dist A B = 2 * p.t) :
    Walk (fun Y Z => MatchesSides a b c A Y Z ∧ MatchesSides a b c B Y Z)
      (3 * (2 * p.n + 1)) X X := by
  obtain ⟨f, hf, hg, hstart⟩ := frame_of_step p hA hB hAB
  let R (Y Z : Space) := MatchesSides a b c A Y Z ∧ MatchesSides a b c B Y Z
  let δ := p.α + p.β + p.γ
  have ha := (mul_pos two_pos p.ht).trans p.ha
  have hb := (mul_pos two_pos p.ht).trans p.hb
  have hc := (mul_pos two_pos p.ht).trans p.hc
  have rounds (m : ℕ) : Walk R (3 * m) X (f.pt p.r (m * δ)) := by
    induction m with
    | zero => simpa [hstart] using Walk.nil R X
    | succ m ih =>
      let θ : ℝ := m * δ
      let Y := f.pt p.s (θ + p.α)
      let Z := f.pt p.u (θ + p.α + p.β)
      have e₁ : R (f.pt p.r θ) Y :=
        ⟨Or.inl ⟨f.dist_pole hf p.ra ha _, f.dist_pole hf p.sb hb _, f.chord p.ab hc _⟩,
         Or.inl ⟨f.dist_pole hg p.ra ha _, f.dist_pole hg p.sb hb _, f.chord p.ab hc _⟩⟩
      have e₂ : R Y Z :=
        ⟨Or.inr (Or.inl ⟨f.dist_pole hf p.sb hb _, f.dist_pole hf p.uc hc _, f.chord p.bc ha _⟩),
         Or.inr (Or.inl ⟨f.dist_pole hg p.sb hb _, f.dist_pole hg p.uc hc _, f.chord p.bc ha _⟩)⟩
      have e₃ : R Z (f.pt p.r (θ + p.α + p.β + p.γ)) :=
        ⟨Or.inr (Or.inr ⟨f.dist_pole hf p.uc hc _, f.dist_pole hf p.ra ha _, f.chord p.ca hb _⟩),
         Or.inr (Or.inr ⟨f.dist_pole hg p.uc hc _, f.dist_pole hg p.ra ha _, f.chord p.ca hb _⟩)⟩
      rw [show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by omega,
        show ((m + 1 : ℕ) : ℝ) * δ = θ + p.α + p.β + p.γ by unfold θ δ; push_cast; ring]
      exact ((ih.snoc e₁).snoc e₂).snoc e₃
  have hend : f.pt p.r (((2 * p.n + 1 : ℕ) : ℝ) * δ) = X := by
    unfold δ
    push_cast
    rw [p.period, ← hstart]
    unfold Frame.pt Frame.vec
    rw [← zero_add ((p.k : ℝ) * (2 * π)), cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  exact hend ▸ rounds (2 * p.n + 1)

/-- **Lemma 2.1** of Hexagon 2611.01120v1. A single separation ε works for all
three choices of the starting radius. Every edge of the odd closed walk forms
a copy of the prescribed triangle with either pole. -/
theorem exists_odd_closed_walk (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h₁ : a < b + c) (h₂ : b < c + a) (h₃ : c < a + b) :
    ∃ ε : ℝ, 0 < ε ∧ ε < min a (min b c) ∧
      ∀ A B : Space, dist A B = ε → ∀ s ∈ ({a, b, c} : Set ℝ),
      ∀ X : Space, dist X A = s → dist X B = s →
      ∃ (N : ℕ) (W : ℕ → Space), 0 < N ∧ Odd N ∧ W 0 = X ∧ W N = X ∧
        ∀ i < N, MatchesSides a b c A (W i) (W (i + 1)) ∧
          MatchesSides a b c B (W i) (W (i + 1)) := by
  obtain ⟨p⟩ := exists_steps ha hb hc h₁ h₂ h₃
  refine ⟨2 * p.t, mul_pos two_pos p.ht, lt_min p.ha (lt_min p.hb p.hc), ?_⟩
  intro A B hAB s hs X hA hB
  rw [dist_comm] at hA hB
  have hodd : Odd (3 * (2 * p.n + 1)) := ⟨3 * p.n + 1, by omega⟩
  have hpos : 0 < 3 * (2 * p.n + 1) := by omega
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  rcases hs with rfl | rfl | rfl
  · obtain ⟨W, hw, hw', hstep⟩ := p.closed_walk hA hB hAB
    exact ⟨_, W, hpos, hodd, hw, hw', hstep⟩
  · obtain ⟨W, hw, hw', hstep⟩ := p.rotate.closed_walk hA hB hAB
    exact ⟨_, W, hpos, hodd, hw, hw', fun i hi =>
      ⟨(hstep i hi).1.unrotate, (hstep i hi).2.unrotate⟩⟩
  · obtain ⟨W, hw, hw', hstep⟩ := p.rotate.rotate.closed_walk hA hB hAB
    exact ⟨_, W, hpos, hodd, hw, hw', fun i hi =>
      ⟨(hstep i hi).1.unrotate.unrotate, (hstep i hi).2.unrotate.unrotate⟩⟩

/-- **Lemma 3.1** of Hexagon 2611.01120v1. Any two points on a sphere of
radius s are joined on that sphere by finitely many chords of length h. -/
theorem exists_equal_chord_walk (P : Space) {s h : ℝ} (hh : 0 < h) (hs : h < s)
    {U V : Space} (hu : dist U P = s) (hv : dist V P = s) :
    ∃ (m : ℕ) (Y : ℕ → Space), Y 0 = U ∧ Y m = V ∧ (∀ i ≤ m, dist (Y i) P = s) ∧
      ∀ i < m, dist (Y (i + 1)) (Y i) = h := by
  let R (x y : Space) := dist y P = s ∧ dist y x = h
  let T (y : Space) := ∃ m, Walk R m U y
  have step (x : Space) (_ : dist x P = s) (y : Space) (hy : dist y P = s)
      (hxy : dist x y = h) (hx : T x) : T y := by
    obtain ⟨m, hw⟩ := hx
    exact ⟨m + 1, hw.snoc ⟨hy, (dist_comm y x).trans hxy⟩⟩
  obtain ⟨m, Y, hY, hY', hw⟩ :=
    propagate_sphere P hh hs T step hu hv ⟨0, Walk.nil R U⟩
  refine ⟨m, Y, hY, hY', ?_, fun i hi => (hw i hi).2⟩
  rintro (_ | i) hi
  · rwa [hY]
  · exact (hw i hi).1

end TopComb.RamseyTriangle
