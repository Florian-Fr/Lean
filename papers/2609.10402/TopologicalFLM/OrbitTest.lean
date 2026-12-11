module

public import TopologicalFLM.EquivariantSampling
public import TopologicalFLM.SampleLaw
public import TopologicalFLM.SamplingFactor

@[expose] public section
noncomputable section
namespace TopologicalFLM.OrbitTest
open TopComb

open Set Topology Finset TauCeti ConnectedCover EquivariantMorse Sampling Permutations
open scoped Classical Permutations
variable {G J : Type} [Group G] [Fintype G] [Fintype J] [MulAction G J]

variable (R : J → J → Prop)
def test : Kernel J
  | [i,j] => if R i j then 0 else 1
  | _ => 0
omit [Fintype J] in
theorem unit : Sampling.Unit (test R) := by intro l;unfold test;split <;> simp [Set.mem_Icc]; split <;> norm_num
omit [Fintype G] [Fintype J] in
theorem invariant (h : ∀ (t : G) i j,R (t • i) (t • j) ↔ R i j) : KernelInv G (test R) := by
  intro t l
  rcases l with _|⟨i,_|⟨j,_|⟨k,l⟩⟩⟩ <;> simp [test,h]

omit [Fintype G] in
/-- If a nonidentity t fixes the distribution, two independently sampled
labels fail the compatibility test with probability at least 1/2. -/
theorem free (unq : ∀ (t : G) i j,R i j → R i (t • j) → t=1) :
    FreeOn G (region 2 (test R) (1/2)) := by
  intro p hp t he
  by_contra! ht
  have inv (j : J) : p (t • j) = p j := by
    have h := congrFun he (t • j)
    change p (t⁻¹ • (t • j)) = p (t • j) at h
    simpa using h.symm
  let B := fun i j => test R [i,j]
  have pair (i j) : 1 ≤ B i j + B i (t • j) := by
    unfold B test
    by_cases h : R i j
    · have := mt (unq t i j h) ht
      simp [h,this]
    simp [h];split <;> norm_num
  have half (i) : (1:ℝ)/2 ≤ ∑ j,p j*B i j := by
    have hs := Equiv.sum_comp (MulAction.toPerm t) (fun j => p j*B i j)
    change (∑ j,p (t • j)*B i (t • j)) = _ at hs
    simp_rw [inv] at hs
    have h : 1 ≤ (∑ j,p j*B i j)+(∑ j,p j*B i (t • j)) := calc
      _ = ∑ j,p j*1 := by simp [hp.1.2]
      _ ≤ ∑ j,p j*(B i j+B i (t • j)) := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (pair i j) (hp.1.1 j)
      _ = _ := by simp only [mul_add,sum_add_distrib]
    linarith
  apply hp.2.not_ge
  change _ ≤ ∑ i,p i*(∑ j,p j*B i j)
  calc
    _ = ∑ i,p i*((1:ℝ)/2) := by rw [←sum_mul,hp.1.2,one_mul]
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (half i) (hp.1.1 i)

variable {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] [NormalSpace X]
  (S : J → Set X) (hs : ∀ (t : G) i x,x ∈ S i → t • x ∈ S (t • i))
def meet (i j : J) := ∃ x,x ∈ S i ∧ x ∈ S j
omit [Fintype G] [Fintype J] [TopologicalSpace X] [ContinuousConstSMul G X] [NormalSpace X] in
include hs in
theorem meet_inv (t : G) (i j) : meet S (t • i) (t • j) ↔ meet S i j := by
  constructor
  · rintro ⟨x,h,k⟩
    exact ⟨t⁻¹ • x,by simpa using hs t⁻¹ _ _ h,by simpa using hs t⁻¹ _ _ k⟩
  rintro ⟨x,h,k⟩;exact ⟨_,hs t _ _ h,hs t _ _ k⟩

theorem barycentric (ho : ∀ i,IsOpen (S i)) (hc : ∀ x,∃ i,x ∈ S i) :
    letI := (stable_zero (invariant (meet S) (meet_inv S hs)) 2).act
    ∃ f : C(X,zeros 2 (test (meet S))),Equivariant G f := by
  obtain ⟨f,hf⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite
    (s := Set.univ) isClosed_univ S ho (locallyFinite_of_finite _) (fun x _ => Set.mem_iUnion.mpr (hc x))
  have hf1 (x : X) : ∑ j, f j x = 1 := by simpa only [finsum_eq_sum_of_fintype] using f.sum_eq_one (Set.mem_univ x)
  let w (x : X) (i : J) := (∑ t : G,f (t • i) (t • x)) / Fintype.card G
  have cw : Continuous w := continuous_pi fun i => (continuous_finsetSum _ (fun t _ =>
    (f _).continuous.comp (continuous_const_smul t))).div_const _
  have mem (x : X) : w x ∈ simplex J := by
    have hp : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
    refine ⟨fun i => div_nonneg (sum_nonneg fun _ _ => f.nonneg _ _) hp.le,?_⟩
    unfold w;rw [←sum_div,sum_comm]
    have h (t : G) : ∑ i,f (t • i) (t • x) = 1 := (Equiv.sum_comp (MulAction.toPerm t) (fun i => f i (t • x))).trans (hf1 _)
    simp [h,hp.ne']
  have support (x : X) (i) (h : w x i ≠ 0) : x ∈ S i := by
    by_contra hn
    have zero (t : G) : f (t • i) (t • x) = 0 := by
      by_contra! hh
      have ht := hs t⁻¹ _ _ (hf _ (subset_tsupport _ hh))
      simp only [inv_smul_smul] at ht;contradiction
    exact h (by simp [w,zero])
  have hz (x : X) : w x ∈ zeros 2 (test (meet S)) := by
    refine ⟨mem _,?_⟩
    change (∑ i,w x i*(∑ j,w x j*test (meet S) [i,j])) = 0
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : w x i = 0
    · simp [hi]
    apply mul_eq_zero_of_right
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : w x j=0
    · simp [hj]
    have he : meet S i j := ⟨x,support x i hi,support x j hj⟩
    simp [test,he]
  refine ⟨⟨fun x => ⟨w x,hz x⟩,cw.subtype_mk _⟩,fun t x => Subtype.ext (funext (fun i => ?_))⟩
  change w (t • x) i = w x (t⁻¹ • i)
  unfold w
  rw [←Equiv.sum_comp (Equiv.mulRight t) (fun s : G => f (s • t⁻¹ • i) (s • x))]
  simp [mul_smul]

include hs in
theorem orbit_model (density : DensityInput) (lift : CoverLiftInput) (hn : 2 ≤ Fintype.card J)
    (ho : ∀ i,IsOpen (S i)) (hc : ∀ x,∃ i,x ∈ S i)
    (unq : ∀ (t : G) i j,meet S i j → meet S i (t • j) → t=1) :
    ∃ (W : FreeModel G ⌊4*Real.log (Fintype.card J)^2⌋₊) (j : C(X,W.total)),Equivariant G j := by
  let b := test (meet S)
  have hi := invariant _ (meet_inv S hs)
  let _ := (stable_zero hi 2).act
  obtain ⟨f,hf⟩ := barycentric S hs ho hc
  have hm := sharp_sampling density lift hn (by decide) (unit (meet S)) hi (by norm_num) (free _ unq)
  rw [show Sampling.bound 2 (1/2) (Fintype.card J)/4 = 4*Real.log (Fintype.card J)^2 by unfold Sampling.bound;ring] at hm
  obtain ⟨W,j,_,hj,_⟩ := hm
  exact ⟨W,j.comp f,fun t x => (congrArg j (hf t x)).trans (hj _ _)⟩
end TopologicalFLM.OrbitTest
