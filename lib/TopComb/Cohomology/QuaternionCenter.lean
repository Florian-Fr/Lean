module

public import TopComb.Cohomology.QuaternionSphereAction
public import TopComb.GroupTheory.NormalPlanePresentations
import TopComb.GroupTheory.RealParity

/-!
# The involution in a generalized quaternion group

Every nontrivial subgroup contains the unique involution. An order-eight
quaternion subgroup contains it as well, allowing us to use the four-column
calculation for any generalized quaternion group.
-/

@[expose] public section

noncomputable section

open Subgroup

namespace TopComb.QuaternionAction

open Volovikov.Periodicity BorelCyclicDegrees BorelEuler NormalPlane

variable {G : Type*} [Group G] {k : ℕ} (e : G ≃* QuaternionGroup (2^(k+1)))

include e in
theorem is_two_group : IsPGroup 2 G := by
  apply IsPGroup.of_card (n := 2 + (k+1))
  rw [Nat.card_congr e.toEquiv,Nat.card_eq_fintype_card,QuaternionGroup.card,pow_add 2 2 (k+1)]
  rfl

variable [Finite G] {z : G}

include e in
theorem involution_mem (hc : z ∈ center G) (ho : orderOf z = 2) {g : G} (hg : g ≠ 1) :
    z ∈ zpowers g := by
  let H := closure ({z,g} : Set G)
  have hs : ({z,g} : Set G).Pairwise Commute := by
    intro a ha b hb hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact Commute.refl _ | exact mem_center_iff.mp hc _ | exact (mem_center_iff.mp hc _).symm
  have : IsMulCommutative H := isMulCommutative_closure hs
  have hG := is_two_group e
  have hab := (abelian_cyclic_iff hG).mpr (Or.inr ⟨rfl,k,⟨e.symm⟩⟩)
  have : IsCyclic H := hab H fun _ hu _ hv => setLike_mul_comm hu hv
  apply mem_zpowers_of_order_dvd (A := H) (subset_closure (by simp)) (subset_closure (by simp))
  rw [ho,← Nat.card_zpowers]
  exact (hG.to_subgroup (zpowers g)).card_eq_or_dvd.resolve_left
    (fun h => zpowers_ne_bot.mpr hg (card_eq_one.mp h))

include e in
theorem order_eight_subgroup (hc : z ∈ center G) (ho : orderOf z = 2) :
    ∃ f : Q →* G, Function.Injective f ∧ f qz = z := by
  obtain ⟨i,j,hi,hj,hji⟩ := BorelSmith.quaternion_roots e z ho
  have hz : z ≠ 1 := by intro h; rw [h,orderOf_one] at ho; contradiction
  have hz2 : z * z = 1 := by rw [←sq]; exact orderOf_dvd_iff_pow_eq_one.mp ho.dvd
  have hi2 : i ^ 2 = z := by rw [sq,hi]
  have hi4 : orderOf i = 4 := by
    have hd := orderOf_dvd_iff_pow_eq_one.mpr (show i ^ 4 = 1 by
      rw [show 4 = 2 * 2 by decide,pow_mul,hi2,sq,hz2])
    have hne : ¬ orderOf i ∣ 2 := fun h => hz (hi2.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
    obtain ⟨u,hu,he⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 2)).mp hd
    have : u = 2 := by
      by_contra h
      exact hne (by rw [he];simpa only [pow_one] using pow_dvd_pow 2 (show u ≤ 1 by omega))
    rw [he,this]
    rfl
  have hni : j * i ≠ i * j := fun h => hz (mul_left_cancel (a := i * j)
    (hji.symm.trans (h.trans (mul_one _).symm)))
  have hne : j ∉ zpowers i := fun h => hni (setLike_mul_comm h (mem_zpowers i))
  have hinv : MulAut.conj j i = i⁻¹ := by
    rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul,hji,mul_assoc,mem_center_iff.mp hc,
      ← mul_assoc,show i * z = i⁻¹ from eq_inv_of_mul_eq_one_right
        (by rw [←mul_assoc,hi,hz2])]
  obtain ⟨f,hf⟩ := quaternion_embedding (n := 2) hi4 hne hinv (by rw [sq,hj,hi2])
  have hq : f qz ≠ 1 := fun h => (show qz ≠ 1 by decide) (hf (h.trans (map_one f).symm))
  have hq2 : f qz ^ 2 = 1 := by rw [← map_pow, show qz ^ 2 = 1 by decide,map_one]
  obtain ⟨m,hm⟩ := mem_powers_iff_mem_zpowers.mpr (involution_mem e hc ho hq)
  change f qz ^ m = z at hm
  refine ⟨f,hf,?_⟩
  rcases Nat.even_or_odd m with ⟨t,ht⟩ | ⟨t,ht⟩
  · exact (hz (by rw [←hm,ht,←two_mul,pow_mul,hq2,one_pow])).elim
  · rw [←hm,ht,pow_succ,pow_mul,hq2,one_pow,one_mul]

/-- The unique involution common to all nontrivial subgroups. -/
def centralElement (e : G ≃* QuaternionGroup (2^(k+1))) : G := by
  have : Nontrivial G := e.symm.injective.nontrivial
  exact (central_element (is_two_group e)).choose

theorem centralElement_spec : centralElement e ∈ center G ∧ orderOf (centralElement e) = 2 := by
  have : Nontrivial G := e.symm.injective.nontrivial
  exact (central_element (is_two_group e)).choose_spec

/-- The inclusion of the order-two subgroup in G. -/
def centralHom : Cg 2 →* G :=
  let f := fun a : Cg 2 => if a = 1 then 1 else centralElement e
  MonoidHom.mk' f (by
    have hs : centralElement e * centralElement e = 1 := by
      rw [←sq]; exact orderOf_dvd_iff_pow_eq_one.mp (centralElement_spec e).2.dvd
    have h : ∀ t : Cg 2, t = 1 ∨ t = generator := by decide
    intro a b
    rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;>
      simp [f,show generator ≠ 1 by decide,show generator * generator = 1 by decide,hs])

theorem centralHom_generator : centralHom e generator = centralElement e := by
  change (if generator = 1 then 1 else centralElement e) = _
  rw [ite_eq_right (by decide)]

variable (X : Type) [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- Restriction to the central subgroup of order two, identified with ℤ/2. -/
abbrev centralAction : MulAction (Cg 2) X := MulAction.compHom X (centralHom e)

theorem continuous_central : letI := centralAction e X; ContinuousConstSMul (Cg 2) X := by
  let := centralAction e X
  exact ⟨fun g => continuous_const_smul (centralHom e g)⟩

end TopComb.QuaternionAction
