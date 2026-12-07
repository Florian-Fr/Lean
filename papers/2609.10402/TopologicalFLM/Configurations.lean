module

public import TopologicalFLM.SphereProducts

@[expose] public section
noncomputable section
namespace TopologicalFLM.Geometry

open CategoryTheory TauCeti Topology Postnikov ContinuousMap
variable {V X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Fintype V] (K : AbstractSimplicialComplex V)

open MonoidalCategory CartesianMonoidalCategory
abbrev Vec (q : ℕ) := EuclideanSpace ℝ (Fin q)
abbrev Conf (q n : ℕ) := {x : Fin n → Vec q // Function.Injective x}
abbrev S (d : ℕ) := TopCat.sphere.{0} d
abbrev Directions (d n : ℕ) := Fin n → S d
abbrev val {d : ℕ} (x : S d) : Vec (d+1) := x.down.val
theorem norm_val {d} (x : S d) : ‖val x‖ = 1 := mem_sphere_zero_iff_norm.mp x.down.2

theorem detection (e : HomotopyEquiv K.Realization X) {r d M} {x : H X M d}
    (gen : Generated X r M d x) (hn : x ≠ 0) (hd : 0 < d) : Estimates r d (Fintype.card V) :=
  homotopy_generated_bound K (nodes K hd (pull_ne e hn)) e gen hn

theorem pull_retract (f : C(X,Y)) (g : C(Y,X)) (h : Function.RightInverse g f)
    {M : Coeff} {d} {x : H Y M d} (hx : x ≠ 0) : pull f M d x ≠ 0 := by
  intro he
  have hh := pull_comp g f M d x
  rw [show f.comp g = ContinuousMap.id _ from ContinuousMap.ext h,he,map_zero] at hh
  exact hx (by simpa [pull] using hh)

theorem dir_top (d n : ℕ) (hd : 0 < d) (hn : 0 < n) :
    ∃ x : H (Directions d n) integers (n*d), Generated _ d _ _ x ∧ x ≠ 0 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  induction n with
  | zero => contradiction
  | succ n ih =>
    let T := S (d+1)
    rcases eq_or_ne n 0 with rfl|hne
    · let f : C(Directions (d+1) 1,T) := ⟨fun x => x 0,continuous_apply _⟩
      let g : C(T,Directions (d+1) 1) := ⟨fun x _ => x,by fun_prop⟩
      obtain ⟨x,hx,h⟩ := generated_top [d+1] (r := d+1) (by simp) (by simp)
      rw [show (0+1)*(d+1) = [d+1].sum by simp]
      exact ⟨_,hx.map f,pull_retract f g (fun _ => rfl) h⟩
    let Y := TopCat.of (Directions (d+1) n)
    let f : C(Directions (d+1) (n+1),(T ⊗ Y : TopCat)) := ⟨fun x => (x 0,fun i => x i.succ),
      (continuous_apply _).prodMk (continuous_pi fun i => continuous_apply _)⟩
    let g : C((T ⊗ Y : TopCat),Directions (d+1) (n+1)) := ⟨fun x => Fin.cons x.1 x.2,continuous_pi
      (Fin.cases continuous_fst (fun i => (continuous_apply i).comp continuous_snd))⟩
    obtain ⟨x,hx,h⟩ := ih (by omega)
    obtain ⟨z,hz,hz'⟩ := add_factor Y (d := d) le_rfl x hx h
    rw [Nat.succ_mul]
    exact ⟨_,hz.map f,pull_retract f g (fun _ => rfl) hz'⟩

variable {n d : ℕ}
def points (x : Directions d n) : Fin (n+1) → Vec (d+1) :=
  Fin.cons 0 (fun i => (i.succ.val:ℝ) • val (x i))
theorem norm_points (x : Directions d n) (i : Fin (n+1)) : ‖points x i‖ = i.val := by
  induction i using Fin.cases with
  | zero => simp [points]
  | succ i => rw [points,Fin.cons_succ,norm_smul,norm_val,mul_one,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]

def place (d n) : C(Directions d n,Conf (d+1) (n+1)) := by
  have h (x : Directions d n) : Function.Injective (points x) := by
    intro i j he
    have := congrArg norm he
    rw [norm_points,norm_points] at this
    exact Fin.ext (Nat.cast_injective this)
  refine ⟨fun x => ⟨points x,h x⟩,(continuous_pi fun i => ?_).subtype_mk _⟩
  induction i using Fin.cases with
  | zero => exact continuous_const
  | succ i =>
    have hv : Continuous (val (d := d)) := continuous_subtype_val.comp continuous_uliftDown
    change Continuous (fun x : Directions d n => (i.succ.val:ℝ) • val (x i))
    have hi : Continuous (fun x : Directions d n => x i) := continuous_apply i
    exact (hv.comp hi).const_smul (i.succ.val:ℝ)

def diff (i : Fin n) (x : Conf (d+1) (n+1)) := x.val i.succ - x.val 0
theorem diff_ne (i : Fin n) (x : Conf (d+1) (n+1)) : diff i x ≠ 0 :=
  sub_ne_zero.mpr (x.2.ne (Fin.succ_ne_zero i))
def read (d n) : C(Conf (d+1) (n+1),Directions d n) := by
  let a : Fin n → Conf (d+1) (n+1) → Vec (d+1) := fun i x => ‖diff i x‖⁻¹ • diff i x
  have hm (i x) : a i x ∈ Metric.sphere 0 1 := mem_sphere_zero_iff_norm.mpr (by simp [a,norm_smul,diff_ne])
  refine ⟨fun x i => ⟨⟨a i x,hm i x⟩⟩,continuous_pi fun i => ?_⟩
  have hi : Continuous (diff (d := d) i) := ((continuous_apply _).comp continuous_subtype_val).sub ((continuous_apply _).comp continuous_subtype_val)
  exact continuous_uliftUp.comp (((hi.norm.inv₀ fun x => norm_ne_zero_iff.mpr (diff_ne i x)).smul hi).subtype_mk _)

theorem retract (d n) : Function.RightInverse (place d n) (read d n) := by
  intro x;funext i
  apply ULift.ext
  apply Subtype.ext
  change ‖points x i.succ - points x 0‖⁻¹ • (points x i.succ - points x 0) = val (x i)
  rw [show points x 0 = 0 from rfl,sub_zero,norm_points]
  have hp : (0:ℝ) < i.succ.val := by exact_mod_cast (show 0 < i.succ.val by simp)
  rw [points,Fin.cons_succ,inv_smul_smul₀ hp.ne']

/-- The configuration space estimate of §4.5, with integer coefficients. -/
theorem ordered (q n : ℕ) (hq : 2 ≤ q) (hn : 2 ≤ n) (e : HomotopyEquiv K.Realization (Conf q n)) :
    Estimates (q-1) ((q-1)*(n-1)) (Fintype.card V) := by
  cases q with | zero => omega | succ d =>
  cases n with | zero => omega | succ m =>
  obtain ⟨x,hx,h⟩ := dir_top d m (by omega) (by omega)
  simp only [Nat.add_sub_cancel,mul_comm d m]
  exact detection K e (hx.map (read d m)) (pull_retract _ _ (retract _ _) h) (Nat.mul_pos (by omega) (by omega))
end TopologicalFLM.Geometry
