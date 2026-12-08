module

public import TopologicalFLM.GrassmannProjective
public import TauCeti.Topology.Grassmannian.DirectSum

@[expose] public section
noncomputable section
namespace TopologicalFLM.Geometry

open CategoryTheory TauCeti Topology Postnikov ContinuousMap
variable {V X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Fintype V] (K : AbstractSimplicialComplex V)

abbrev Gr := finiteGrassmannian
abbrev CGr := Gr ℂ
abbrev RGr := Gr ℝ
abbrev Flags (n : ℕ) := {s : (i : Fin n) → CGr i.val n // ∀ i j,i ≤ j → (s i).val ≤ (s j).val}

/-- The standard hyperplane class of a smooth projective variety has
nonzero top power (Plücker and flag embeddings, v2 [17]). -/
def ComplexGrInput := ∀ k n,k ≤ n → HasPower (CGr k n) ℚ 2 (k*(n-k))
def FlagInput := ∀ n,Nonempty (Flags n) ∧ HasPower (Flags n) ℚ 2 (n*(n-1)/2)

theorem complex_grassmannian (h : ComplexGrInput) (k n) (hk : k ≤ n) (e : HomotopyEquiv K.Realization (CGr k n)) :
    Estimates 2 (2*(k*(n-k))) (Fintype.card V) := by
  have : Nonempty (CGr k n) := finiteGrassmannian.nonempty_iff_le.mpr hk
  exact power_bound K e (by decide) (h k n hk)
theorem flags (h : FlagInput) (n) (e : HomotopyEquiv K.Realization (Flags n)) :
    Estimates 2 (2*(n*(n-1)/2)) (Fintype.card V) := by
  have := (h n).1
  exact power_bound K e (by decide) (h n).2

def includePlane (k n u v) (W : RGr u v) : C(RGr k n,RGr (k+u) (n+v)) :=
  ⟨fun y => finiteGrassmannian.blockSum y W,finiteGrassmannian.continuous_blockSum.comp (continuous_id.prodMk continuous_const)⟩

/-- The portion of the classical degree-doubling isomorphism used here.
The classes can both be negated so the complex one is Plücker's hyperplane class.
Intertwining multiplication by the distinguished generator is sufficient. -/
structure Doubling (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (c : Class X ℚ 2) (p : Class Y ℚ 4) where
  phi (l : ℕ) : Class X ℚ (2*(l+1)) → Class Y ℚ (4*(l+1))
  inj (l) : Function.Injective (phi l)
  zero (l) : phi l 0 = 0
  first : phi 0 (posPower c 0) = posPower p 0
  step (l) (x : Class X ℚ (2*(l+1))) :
    phi (l+1) (cup (multiplication ℚ) (Nat.mul_succ _ _).symm x c) =
    cup (multiplication ℚ) (Nat.mul_succ _ _).symm (phi l x) p

theorem Doubling.transport {c : Class X ℚ 2} {p : Class Y ℚ 4} (t : Doubling X Y c p) (l) :
    t.phi l (posPower c l) = posPower p l := by
  induction l with
  | zero => exact t.first
  | succ l ih => rw [posPower,posPower,t.step,ih]

/-- Classical inputs [17,43], naturality and stability of Pontryagin classes,
and the checked projective-space calculation at rank or corank one. -/
structure GrassmannInput where
  p (k n : ℕ) : Class (RGr k n) ℚ 4
  c (k n : ℕ) : Class (CGr k n) ℚ 2
  hyperplane (a b l : ℕ) : a*b=l+1 → posPower (c a (a+b)) l ≠ 0
  doubling (a b : ℕ) : Nonempty (Doubling _ _ (c a (a+b)) (p (2*a) (2*a+2*b)))
  stable (k n u v : ℕ) (W : RGr u v) : pull (includePlane k n u v W) _ _ (p (k+u) (n+v)) = p k n
  lines (k n : ℕ) : k ≤ n → (k=1 ∨ n-k=1) → HasPower (RGr k n) (ZMod 2) 1 (k*(n-k)) :=
    real_grassmannian_line_powers k n

theorem even_power (t : GrassmannInput) (a b l : ℕ) (hl : a*b=l+1) :
    posPower (t.p (2*a) (2*a+2*b)) l ≠ 0 := by
  obtain ⟨f⟩ := t.doubling a b
  intro he
  apply t.hyperplane a b l hl
  exact f.inj l ((f.transport l).trans (he.trans (f.zero l).symm))

/-- Restriction to the even-rank, even-corank Grassmannian detects the power
of any stable degree-four class. -/
theorem grassmann_power_of_even {p : ∀ k n, Class (RGr k n) ℚ 4}
    (stable : ∀ k n u v (W : RGr u v), pull (includePlane k n u v W) _ _ (p (k+u) (n+v)) = p k n)
    (k n a b u v l : ℕ) (hu : u ≤ v)
    (hk : k = 2*a+u) (hn : n = (2*a+2*b)+v)
    (evenPower : posPower (p (2*a) (2*a+2*b)) l ≠ 0) : posPower (p k n) l ≠ 0 := by
  subst k;subst n
  obtain ⟨W⟩ : Nonempty (RGr u v) := finiteGrassmannian.nonempty_iff_le.mpr hu
  intro he
  have hm := power_map (p (2*a+u) (2*a+2*b+v)) (includePlane (2*a) (2*a+2*b) u v W) l
  rw [stable,he,map_zero] at hm
  exact evenPower hm.symm

theorem grassmann_power (t : GrassmannInput) (k n a b u v l : ℕ) (hu : u ≤ v)
    (hk : k = 2*a+u) (hn : n = (2*a+2*b)+v) (hl : a*b=l+1) : posPower (t.p k n) l ≠ 0 :=
  grassmann_power_of_even t.stable k n a b u v l hu hk hn (even_power t a b l hl)

def Scaled (C : ℝ) (d N : ℕ) := (d:ℝ) ≤ C*Real.log (N:ℝ)^2 ∧ Real.exp (Real.sqrt ((d:ℝ)/C)) ≤ N
theorem rescale {r d N D : ℕ} (h : Estimates r d N) {C : ℝ} (hc : 0 < C) (hD : (D:ℝ)*constant r ≤ d*C) :
    Scaled C D N := by
  have hratio := (div_le_div_iff₀ hc (constant_pos r)).mpr hD
  refine ⟨?_,(Real.exp_le_exp.mpr (Real.sqrt_le_sqrt hratio)).trans h.2⟩
  rw [mul_comm];exact (div_le_iff₀ hc).mp (hratio.trans ((div_le_iff₀ (constant_pos r)).mpr (by rw [mul_comm];exact h.1)))

/-- The vertex estimate uses one rational power in the target Grassmannian,
together with the verified projective cases. -/
theorem real_grassmannian_of_power (k n) (hk : k ≤ n)
    (power : HasPower (RGr k n) ℚ 4 ((k/2)*((n-k)/2))) (e : HomotopyEquiv K.Realization (RGr k n)) :
    Scaled (9/4*constant 4) (k*(n-k)) (Fintype.card V) := by
  have : Nonempty (RGr k n) := finiteGrassmannian.nonempty_iff_le.mpr hk
  have hc := constant_pos 4
  by_cases h0 : k*(n-k)=0
  · rw [h0];exact rescale (estimate_zero K 4 e) (by positivity) (by simp)
  by_cases h1 : k=1 ∨ n-k=1
  · have h := power_bound K e (by decide) (real_grassmannian_line_powers k n hk h1)
    rw [one_mul] at h
    exact rescale h (by positivity) (mul_le_mul_of_nonneg_left (by norm_num [constant_eq,Nat.factorial]) (by positivity))
  let a := k/2
  let b := (n-k)/2
  have hk' : k ≠ 0 := fun he => h0 (by simp [he])
  have hn' : n-k ≠ 0 := fun he => h0 (by simp [he])
  have hp : k*(n-k) ≤ 9*(a*b) := calc
    _ ≤ (3*a)*(3*b) := Nat.mul_le_mul (by unfold a;omega) (by unfold b;omega)
    _ = _ := by ring
  apply rescale (power_bound K e (by decide) power) (by positivity)
  have hh := mul_le_mul_of_nonneg_right (show (↑(k*(n-k)):ℝ) ≤ 9*(a*b:ℕ) by exact_mod_cast hp) hc.le
  push_cast at hh ⊢
  linarith

theorem real_grassmannian (t : GrassmannInput) (k n) (hk : k ≤ n) (e : HomotopyEquiv K.Realization (RGr k n)) :
    Scaled (9/4*constant 4) (k*(n-k)) (Fintype.card V) :=
  real_grassmannian_of_power K k n hk (fun l hl => ⟨_, grassmann_power t k n (k/2) ((n-k)/2)
    (k%2) (k%2+(n-k)%2) l (by omega) (by omega) (by omega) hl⟩) e

end TopologicalFLM.Geometry
