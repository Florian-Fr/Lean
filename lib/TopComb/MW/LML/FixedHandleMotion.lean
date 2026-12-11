module

public import TopComb.MW.LML.FixedRegularWall
public import TopComb.Unknot.VertexMove
public import TauCeti.Topology.PL.Lipschitz

@[expose] public section

/-!
# Shifting a regular angular level while preserving the neighborhood gauge

A finite family of local unit-slope directions gives one bounded PL vector
field. Each new direction fills only the part of the translation not already
provided by the preceding patches. Small translations by this field preserve
the gauge and shift the height at unit speed on the covered compact set.
-/

noncomputable section
open Set Metric Topology Filter TauCeti

namespace TopComb.MW.LinearFrame.LML
local notation "V" => fun n : ℕ => Fin n → ℝ

variable {n : ℕ} {W : Type*} {f : V n → ℝ} {ψ : V n → W}

/-- A local direction with unit angular speed and zero radial speed. -/
structure HandleDirection (f : V n → ℝ) (ψ : V n → W) where
  c : V n
  r : ℝ
  pos : 0 < r
  inside : ball c r ⊆ Cube n
  v : V n
  move : ∀ a ∈ ball c r, ∀ t : ℝ, a+t • v ∈ ball c r →
    f (a+t • v) = f a+t ∧ ψ (a+t • v)=ψ a

/-- A bounded PL displacement, equal to zero outside the interior of the cube.
The weight is the angular speed; the radial speed vanishes everywhere. -/
structure HandleMotion (f : V n → ℝ) (ψ : V n → W) where
  field : V n → V n
  pl : TauCeti.IsPLOn field (Cube n)
  off : ∀ z ∉ interior (Cube n), field z=0
  bound : ℝ
  bounded : ∀ z, ‖field z‖ ≤ bound
  weight : V n → ℝ
  weight_pl : TauCeti.IsPLOn weight (Cube n)
  unit : ∀ z, weight z ∈ Icc 0 1
  radius : ℝ
  pos : 0 < radius
  shift : ∀ e : ℝ, |e|<radius → ∀ z, f (z+e • field z) = f z+e*weight z ∧ ψ (z+e • field z)=ψ z

/-- Any function of the preserved quantities is also fixed by the motion. -/
def HandleMotion.mapGauge {W' : Type*} (H : HandleMotion f ψ) (g : W → W') : HandleMotion f (g ∘ ψ) :=
  { H with shift := fun e he z => ⟨(H.shift e he z).1,congrArg g (H.shift e he z).2⟩ }

private def HandleMotion.zero (f : V n → ℝ) (ψ : V n → W) : HandleMotion f ψ where
  field := fun _ => 0
  pl := Cap.isPLOn_const _ _
  off := fun _ _ => rfl
  bound := 0
  bounded := by simp
  weight := fun _ => 0
  weight_pl := Cap.isPLOn_const _ _
  unit := fun _ => ⟨le_rfl,zero_le_one⟩
  radius := 1
  pos := zero_lt_one
  shift := by simp

private theorem HandleDirection.bump (d : HandleDirection f ψ) :
    ∃ b : V n → ℝ, TauCeti.IsPLOn b (Cube n) ∧ (∀ z, b z ∈ Icc 0 1) ∧
      (∀ z ∈ ball d.c (d.r/4), b z=1) ∧ ∀ z, 0<b z → z ∈ ball d.c (d.r/2) := by
  let b (z : V n) := max 0 (min 1 (2-(4/d.r)*‖z-d.c‖))
  have pd := Cap.isPLOn_sub (isPLOn_id (Cube n)) (Cap.isPLOn_const d.c _)
  have pn := (isPLOn_norm univ).comp pd (mapsTo_univ _ _)
  refine ⟨b,isPLOn_max (Cap.isPLOn_const 0 _) (isPLOn_min (Cap.isPLOn_const 1 _)
    (Cap.isPLOn_sub (Cap.isPLOn_const 2 _) (isPLOn_const_mul pn (4/d.r))) ),fun z =>
      ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩,fun z hz => ?_,fun z hz => ?_⟩
  · have h : ‖z-d.c‖ < d.r/4 := dist_eq_norm z d.c ▸ hz
    have h' : (4/d.r)*‖z-d.c‖ ≤ 1 := by rw [div_mul_eq_mul_div,(div_le_iff₀ d.pos)]; linarith
    change max 0 (min 1 _) = 1
    rw [min_eq_left (by linarith : 1≤2-(4/d.r)*‖z-d.c‖),max_eq_right zero_le_one]
  · have h : 0 < 2-(4/d.r)*‖z-d.c‖ := lt_of_lt_of_le (lt_of_not_ge (fun h => by
        have e : b z=0 := max_eq_left h
        linarith)) (min_le_right _ _)
    rw [mem_ball,dist_eq_norm]
    rw [div_mul_eq_mul_div,sub_pos,div_lt_iff₀ d.pos] at h
    linarith

private theorem HandleMotion.add_direction (H : HandleMotion f ψ) (d : HandleDirection f ψ) :
    ∃ H' : HandleMotion f ψ, (∀ z, H.weight z=1 → H'.weight z=1) ∧
      ∀ z ∈ ball d.c (d.r/4), H'.weight z=1 := by
  obtain ⟨b,bpl,bu,core,bs⟩ := d.bump
  let total (z : V n) := max (H.weight z) (b z)
  let w (z : V n) := total z-H.weight z
  have wu (z) : w z ∈ Icc 0 1 := ⟨sub_nonneg.2 (le_max_left _ _),
    sub_le_iff_le_add.2 ((max_le (H.unit z).2 (bu z).2).trans (by linarith [(H.unit z).1]))⟩
  have support (z) (hn : w z ≠ 0) : z ∈ ball d.c (d.r/2) := by
    apply bs
    by_contra! h
    exact hn (sub_eq_zero.2 (max_eq_left (h.trans (H.unit z).1)))
  let V' (z : V n) := H.field z+w z • d.v
  let M := H.bound+‖d.v‖
  have Mb (z) : ‖V' z‖ ≤ M := by
    refine (norm_add_le _ _).trans (add_le_add (H.bounded z) ?_)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (wu z).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (wu z).2
  have M0 : 0 ≤ M := (norm_nonneg (V' 0)).trans (Mb 0)
  let τ := min H.radius (d.r/(2*(M+1)))
  have hτ : 0 < τ := lt_min H.pos (div_pos d.pos (by linarith))
  have tp := isPLOn_max H.weight_pl bpl
  refine ⟨⟨V',Cap.isPLOn_add H.pl (Cap.isPLOn_smul_const (Cap.isPLOn_sub tp H.weight_pl) d.v),?_,
    M,Mb,total,tp,fun z => ⟨(H.unit z).1.trans (le_max_left _ _), max_le (H.unit z).2 (bu z).2⟩,
    τ,hτ,?_⟩,fun z h => (max_eq_left ((bu z).2.trans h.ge)).trans h,fun z hz =>
      (max_eq_right ((H.unit z).2.trans (core z hz).ge)).trans (core z hz)⟩
  · intro z hz
    have zero : w z=0 := by
      by_contra h
      have inside := closedBall_subset_ball (by linarith [d.pos] : d.r/2<d.r)
        (ball_subset_closedBall (support z h))
      exact hz (interior_maximal d.inside isOpen_ball inside)
    simp [V',zero,H.off z hz]
  · intro e he z
    have hH := H.shift e (he.trans_le (min_le_left _ _)) z
    by_cases zero : w z=0
    · have diff := sub_eq_zero.1 zero
      simpa only [V',zero,zero_smul,add_zero,diff] using hH
    have close := support z zero
    have er := (lt_div_iff₀ (by linarith : 0<2*(M+1))).1 (he.trans_le (min_le_right _ _))
    have inBall (v : V n) (bound : ‖v‖ ≤ M) : z+e • v ∈ ball d.c d.r := by
      rw [mem_ball]
      refine (dist_triangle _ z _).trans_lt ?_
      rw [dist_eq_norm (z+e • v) z,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
      have m := mul_le_mul_of_nonneg_left bound (abs_nonneg e)
      have c := mem_ball.1 close
      nlinarith [abs_nonneg e]
    have b₀ := inBall (H.field z) ((H.bounded z).trans (le_add_of_nonneg_right (norm_nonneg _)))
    have b₁ := inBall (V' z) (Mb z)
    have eq : (z+e • H.field z)+(e*w z) • d.v = z+e • V' z := by simp [V',smul_add,smul_smul,add_assoc]
    obtain ⟨hf,hψ⟩ := d.move _ b₀ (e*w z) (eq.symm ▸ b₁)
    rw [eq,hH.1] at hf
    rw [eq,hH.2] at hψ
    exact ⟨hf.trans (by dsimp [w]; ring),hψ⟩

/-- Finite regular patches give exact unit speed on an open neighborhood of
any compact subset they cover. -/
theorem exists_handleMotion {X : Set (V n)} (hx : IsCompact X)
    (dirs : ∀ x ∈ X, ∃ d : HandleDirection f ψ, d.c=x) :
    ∃ H : HandleMotion f ψ, ∃ O : Set (V n), IsOpen O ∧ X ⊆ O ∧ ∀ z ∈ O, H.weight z=1 := by
  classical
  choose d hd using fun x : X => dirs x x.2
  let U (x : X) := ball (d x).c ((d x).r/4)
  obtain ⟨I,hi⟩ := hx.elim_finite_subcover U (fun _ => isOpen_ball) (fun x h =>
    mem_iUnion.2 ⟨⟨x,h⟩,by change x∈ball _ _; rw [hd]; exact mem_ball_self (by linarith [(d ⟨x,h⟩).pos])⟩)
  have ind (S : Finset X) : ∃ H : HandleMotion f ψ, ∀ i∈S, ∀ z∈U i, H.weight z=1 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨HandleMotion.zero f ψ,by simp⟩
    | insert i _ _ ih =>
      obtain ⟨H,hH⟩ := ih
      obtain ⟨J,hJ,hi⟩ := H.add_direction (d i)
      exact ⟨J,fun j hj z hz => (Finset.mem_insert.1 hj).elim (fun e => hi z (e ▸ hz)) (fun h => hJ z (hH j h z hz))⟩
  obtain ⟨H,hH⟩ := ind I
  exact ⟨H,_,isOpen_biUnion (fun _ _ => isOpen_ball),hi,fun z hz => by
    obtain ⟨i,hi,hz⟩ := mem_iUnion₂.1 hz
    exact hH i hi z hz⟩

end TopComb.MW.LinearFrame.LML
