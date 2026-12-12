module

public import TopComb.Rips.Critical.CriticalScale
public import TopComb.Rips.Coindex

/-! # Binary forms and the lower bound for the critical scale of the circle

The homogeneous monomials of odd degree `d` give `d+1` real odd coordinates.
A product of at most `d` linear forms of the same parity can be evaluated by a
linear functional of these coordinates on the unit circle.
-/

@[expose] public section

noncomputable section
namespace TopComb.Rips

open TopComb TopComb.Examples Real

local notation "V" n:arg => EuclideanSpace ℝ (Fin n)

/-- The homogeneous monomials of degree `d` in two coordinates. -/
def circleMoment (d : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin (d+1)) :=
  WithLp.toLp 2 (fun i => x 0 ^ (d-i.val) * x 1 ^ i.val)

theorem circleMoment_smul (d : ℕ) (c : ℝ) (x : V 2) :
    circleMoment d (c • x) = c^d • circleMoment d x := by
  ext i
  change (c*x 0)^(d-i.val) * (c*x 1)^i.val = c^d * (x 0^(d-i.val) * x 1^i.val)
  rw [mul_pow,mul_pow,show c^d = c^(d-i.val)*c^i.val by rw [← pow_add]; congr 1; omega]
  ring

theorem circleMoment_neg {d : ℕ} (hd : Odd d) (x : V 2) :
    circleMoment d (-x) = -circleMoment d x := by
  simpa only [neg_one_smul,hd.neg_one_pow] using circleMoment_smul d (-1) x

private def selectCoordinates {m n : ℕ} (e : Fin m → Fin n) : V n →ₗ[ℝ] V m where
  toFun z := WithLp.toLp 2 (fun i => z (e i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem moment_initial (d : ℕ) (x : V 2) :
    selectCoordinates (Fin.castSucc (n := d+1)) (circleMoment (d+1) x) = x 0 • circleMoment d x := by
  ext i
  change x 0^(d+1-i.val)*x 1^i.val = x 0*(x 0^(d-i.val)*x 1^i.val)
  rw [show d+1-i.val = d-i.val+1 by omega, pow_succ]
  ring

private theorem moment_tail (d : ℕ) (x : V 2) :
    selectCoordinates (Fin.succ (n := d+1)) (circleMoment (d+1) x) = x 1 • circleMoment d x := by
  ext i
  change x 0^(d+1-(i.val+1))*x 1^(i.val+1) = x 1*(x 0^(d-i.val)*x 1^i.val)
  rw [Nat.add_sub_add_right,pow_succ]
  ring

private def Represented (d : ℕ) (p : V 2 → ℝ) : Prop :=
  ∃ f : V (d+1) →ₗ[ℝ] ℝ, ∀ x, f (circleMoment d x) = p x

private theorem Represented.mul_linear {d : ℕ} {p : V 2 → ℝ} (hp : Represented d p)
    (g : V 2 →ₗ[ℝ] ℝ) : Represented (d+1) (fun x => p x * g x) := by
  obtain ⟨f,hf⟩ := hp
  let e₀ : V 2 := !₂[1,0]
  let e₁ : V 2 := !₂[0,1]
  have expand (x : V 2) : x = x 0 • e₀ + x 1 • e₁ := by
    ext i
    fin_cases i <;> simp [e₀,e₁]
  refine ⟨g e₀ • (f.comp (selectCoordinates Fin.castSucc)) +
    g e₁ • (f.comp (selectCoordinates Fin.succ)),fun x => ?_⟩
  simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,moment_initial,
    moment_tail,map_smul,hf,smul_eq_mul]
  have hg := congrArg g (expand x)
  simp only [map_add,map_smul,smul_eq_mul] at hg
  rw [hg]
  ring

/-- Multiplying an evaluated degree-`d` functional by one linear form on the
plane gives a functional on the degree-`d+1` homogeneous coordinates. -/
theorem exists_circleMoment_mul_linear {d : ℕ} (f : V (d+1) →ₗ[ℝ] ℝ) (g : V 2 →ₗ[ℝ] ℝ) :
    ∃ F : V (d+1+1) →ₗ[ℝ] ℝ, ∀ x, F (circleMoment (d+1) x) = f (circleMoment d x) * g x :=
  (show Represented d (fun x => f (circleMoment d x)) from ⟨f, fun _ => rfl⟩).mul_linear g

private theorem Represented.add {d : ℕ} {p q : V 2 → ℝ} (hp : Represented d p)
    (hq : Represented d q) : Represented d (fun x => p x+q x) := by
  obtain ⟨f,hf⟩ := hp
  obtain ⟨g,hg⟩ := hq
  exact ⟨f+g,fun x => by rw [LinearMap.add_apply,hf,hg]⟩

private theorem products_represented (L : List (V 2 →ₗ[ℝ] ℝ)) :
    Represented L.length (fun x => (L.map fun g => g x).prod) := by
  induction L with
  | nil => exact ⟨(EuclideanSpace.proj (0 : Fin 1)).toLinearMap,fun x => by simp [circleMoment]⟩
  | cons g L ih => simpa only [List.length_cons,List.map_cons,List.prod_cons,mul_comm] using ih.mul_linear g

private theorem Represented.mul_norm_sq {d : ℕ} {p : V 2 → ℝ} (hp : Represented d p) :
    Represented (d+2) (fun x => p x * (x 0^2+x 1^2)) := by
  let a := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap
  let b := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap
  obtain ⟨f,hf⟩ := ((hp.mul_linear a).mul_linear a).add ((hp.mul_linear b).mul_linear b)
  exact ⟨f,fun x => by rw [hf]; change p x*x 0*x 0+p x*x 1*x 1=p x*(x 0^2+x 1^2); ring⟩

/-- Every product of the same parity and of degree at most `d` is represented
exactly on the circle in the `d+1` homogeneous moment coordinates. -/
theorem exists_moment_functional (L : List (V 2 →ₗ[ℝ] ℝ)) (q : ℕ) :
    ∃ f : V (L.length+2*q+1) →ₗ[ℝ] ℝ, ∀ x : Rips.S 1,
      f (circleMoment (L.length+2*q) x.val) = (L.map fun g => g x.val).prod := by
  have repr (j : ℕ) : Represented (L.length+2*j)
      (fun x => (L.map fun g => g x).prod * (x 0^2+x 1^2)^j) := by
    induction j with
    | zero => simpa using products_represented L
    | succ j ih => simpa only [Nat.mul_succ,Nat.add_assoc,pow_succ,mul_assoc] using ih.mul_norm_sq
  obtain ⟨f,hf⟩ := repr q
  refine ⟨f,fun x => ?_⟩
  have hu : x.val 0 ^ 2 + x.val 1 ^ 2 = 1 := by
    simpa [Fin.sum_univ_two] using (EuclideanSpace.real_norm_sq_eq x.val).symm
  simp [hf,hu]

/-- If a linear functional is strictly positive on the labelled vertices of
each Rips simplex, the barycentric extension of an odd labelling never vanishes. -/
theorem rips_indexLE_of_separated_labels {n d : ℕ} {r : ℝ} (hr : r < π) (h0 : 0 ≤ r)
    (v : Rips.S n → V (d+1)) (odd : ∀ x, v (-x) = -v x)
    (separate : ∀ C : Finset (Rips.S n), C.Nonempty → (∀ x ∈ C, ∀ y ∈ C, Rips.θ x y ≤ r) →
      ∃ f : V (d+1) →ₗ[ℝ] ℝ, ∀ x ∈ C, 0 < f (v x)) :
    IndexLE (Rips.action (Rips.whole n) hr h0) d := by
  classical
  let : DecidableEq (Rips.S n) := Classical.decEq _
  let K := FlagComplex.complex (Rips.graph (Rips.whole n) hr) (Rips.refl (Rips.whole n) hr h0)
  let A := Finsupp.linearCombination ℝ v
  have hA : Continuous (fun p : K.Realization => A p.val) := by
    apply AbstractSimplicialComplex.continuous_iff_faceInclusion.mpr
    intro σ
    have coords : Continuous (fun p : AbstractSimplicialComplex.StandardSimplex σ.val =>
      (p.val : Rips.S n → ℝ)) := continuous_induced_dom
    have face : Continuous (fun p : AbstractSimplicialComplex.StandardSimplex σ.val =>
        ∑ i ∈ σ.val, p.val i • v i) := continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp coords).smul continuous_const
    apply face.congr
    intro p
    simp only [Function.comp_apply,AbstractSimplicialComplex.faceInclusion_val]
    exact (Finsupp.sum_of_support_subset p.val (AbstractSimplicialComplex.StandardSimplex.support_subset p)
      (fun i t => t • v i) (fun _ _ => zero_smul ..)).symm
  apply indexLE_of_nonzero (⟨_,hA⟩)
  · intro p hp
    have hs := AbstractSimplicialComplex.support_mem K p
    obtain ⟨f,hf⟩ := separate p.val.support hs.1 hs.2
    have pos : 0 < ∑ i ∈ p.val.support, p.val i * f (v i) :=
      Finset.sum_pos (fun i hi => mul_pos (AbstractSimplicialComplex.Realization.pos_of_mem_support K p hi)
        (hf i hi)) hs.1
    change A p.val = 0 at hp
    have bad := congrArg f hp
    simp only [A,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,smul_eq_mul,map_zero] at bad
    exact pos.ne' bad
  · intro p
    change A ((FlagComplex.deck (Rips.refl (Rips.whole n) hr h0)).realizationMap p).val = -A p.val
    dsimp only [A]
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,Finsupp.linearCombination_mapDomain]
    change (∑ i ∈ p.val.support, p.val i • v (-i)) = -∑ i ∈ p.val.support, p.val i • v i
    simp only [odd,smul_neg,Finset.sum_neg_distrib]

/-- The geometric sign-change estimate for finite subsets of the unit circle
implies the even-degree lower bound in Theorem 5.1 of arXiv:2301.00246. -/
theorem circleRadius_le_cnk_even_of_separation (l : ℕ) (hl : 0 < l)
    (separate : ∀ C : Finset (Rips.S 1), C.Nonempty →
      (∀ x ∈ C, ∀ y ∈ C, Rips.θ x y < 2*π*l/(2*(l:ℝ)+1)) →
      ∃ L : List (V 2 →ₗ[ℝ] ℝ), Odd L.length ∧ L.length ≤ 2*l-1 ∧
        ∀ x ∈ C, 0 < (L.map fun g => g x.val).prod) :
    2*π*l/(2*(l:ℝ)+1) ≤ cnk 1 (2*l) := by
  have hden : 0 < 2*(l:ℝ)+1 := by positivity
  have hπ : 2*π*l/(2*(l:ℝ)+1) ≤ π := (div_le_iff₀ hden).mpr (by linarith only [pi_pos])
  apply le_cnk hπ
  intro r h0 hr hc
  by_contra! hs
  have hd : Odd (2*l-1) := ⟨l-1,by omega⟩
  have idx := rips_indexLE_of_separated_labels hr h0 (fun x : Rips.S 1 => circleMoment (2*l-1) x.val)
    (fun x => circleMoment_neg hd x.val) (by
      intro C hC pair
      obtain ⟨L,hodd,hdeg,hpos⟩ := separate C hC (fun x hx y hy => (pair x hx y hy).trans_lt hs)
      obtain ⟨j,hj⟩ := hodd
      have rep := exists_moment_functional L ((2*l-1-L.length)/2)
      rw [show L.length+2*((2*l-1-L.length)/2) = 2*l-1 by omega] at rep
      obtain ⟨f,hf⟩ := rep
      exact ⟨f,fun x hx => (hf x).symm ▸ hpos x hx⟩)
  have bound := hc.le_index.trans (idx.index_le (le_refl ((2*l-1:ℕ):ℝ)))
  have upper : (2*l:ℕ) ≤ 2*l-1 := by exact_mod_cast WithTop.coe_le_coe.mp bound
  omega

end TopComb.Rips
