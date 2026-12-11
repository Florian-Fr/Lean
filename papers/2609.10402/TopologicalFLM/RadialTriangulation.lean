module

public import TopologicalFLM.RadialWeights

@[expose] public section
noncomputable section
open Set Topology
namespace TopologicalFLM.Radial
open TopComb

open LP AbstractSimplicialComplex TauCeti.SetLike Examples NormedSpace
namespace Frame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Frame E)
theorem by_anchor {w z : F.Duo} (h : F.OK w) (hh : F.OK z) (he : F.unsigned w = F.unsigned z)
    {a : F.V} (ha : 0 < w.1 a) (ha' : 0 < z.1 a) : w = z := by
  have step (w z : F.Duo) (h : F.OK w) (hh : F.OK z) (he : F.unsigned w = F.unsigned z)
      (ha : 0 < w.1 a) (ha' : 0 < z.1 a) : w.1 ≤ z.1 := by
    obtain ⟨f,hf,h₁,_⟩ := h.2.2.2
    obtain ⟨g,hg,g₁,g₂⟩ := hh.2.2.2
    intro b
    by_contra! hb
    have hwb : 0 < w.1 b := (hh.1 b).trans_lt hb
    have heq : w.1 b + w.2 b = z.1 b + z.2 b := congrFun he b
    have hzb : 0 < z.2 b := by have h' : 0 ≤ w.2 b := h.2.1 b; linarith
    exact F.incompat f g hf hg a b (h₁ a ha) (h₁ b hwb) (g₁ a ha') (g₂ b hzb)
  have eq := le_antisymm (step w z h hh he ha ha') (step z w hh h he.symm ha' ha)
  change w.1 + w.2 = z.1 + z.2 at he
  rw [eq] at he
  exact Prod.ext eq (add_left_cancel he)

theorem unsigned_inj {w z : F.Duo} (h : F.Full w) (h' : F.Full z) (e : F.unsigned w = F.unsigned z) :
    w = z ∨ w = z.swap := by
  have ex : ∃ a, 0 < F.unsigned w a := by
    by_contra! hn
    have hm : F.mass w ≤ 0 := Finset.sum_nonpos fun i _ => hn i
    linarith [h.2]
  obtain ⟨a,ha⟩ := ex
  have one (t : F.Duo) (ht : 0 < F.unsigned t a) : 0 < t.1 a ∨ 0 < t.2 a := by
    change 0 < t.1 a + t.2 a at ht
    by_contra! hh
    linarith [hh.1,hh.2]
  rcases one w ha with hw|hw <;> rcases one z (e ▸ ha) with hz|hz
  · exact Or.inl (F.by_anchor h.1 h'.1 e hw hz)
  · exact Or.inr (F.by_anchor h.1 (h'.1.swap F) (by simp [e]) hw hz)
  · exact Or.inr (F.by_anchor h'.1 (h.1.swap F) (by simp [e]) hz hw |> congrArg Prod.swap |>.symm)
  · exact Or.inl (congrArg Prod.swap (F.by_anchor (h.1.swap F) (h'.1.swap F) (by simp [e]) hw hz))


theorem output_inj {w z : F.Duo} (h : F.Full w) (h' : F.Full z) (he : F.output w = F.output z) : w = z := by
  have dir (w z : F.Duo) (h : F.Full w) (h' : F.Full z) (he : F.output w = F.output z) :
      Asc F.objectives (F.unsigned (w-z)) :=
    h'.1.2.2.1 _ (by simp [h.2,h'.2]) (by simp [he])
      (fun i hi => sub_nonneg.mpr ((le_of_not_gt hi).trans (h.1.1 i)))
      (fun i hi => sub_nonneg.mpr ((le_of_not_gt hi).trans (h.1.2.1 i)))
  have hb := balanced _ (dir w z h h' he) (by rw [← map_neg,neg_sub]; exact dir z w h' h he.symm)
  have hu : F.unsigned w = F.unsigned z := by
    rw [← sub_eq_zero,← map_sub]
    funext i
    exact hb (LinearMap.proj i) (List.mem_map.mpr ⟨i,by simp,rfl⟩)
  rcases F.unsigned_inj h h' hu with e|e
  · exact e
  rw [e,output_swap] at he
  have hz : (2 : ℝ) • F.output z = 0 := by rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp he
  exact (h'.nonzero F ((smul_eq_zero.mp hz).resolve_left (by norm_num))).elim

abbrev D := {w : F.Duo // F.Full w}
def back (w : F.D) : F.D := ⟨w.val.swap,w.property.swap F⟩

theorem unsigned_cont : Continuous F.unsigned := F.unsigned.continuous_of_finiteDimensional
theorem mass_cont : Continuous F.mass := F.mass.continuous_of_finiteDimensional
theorem output_cont : Continuous F.output := F.output.continuous_of_finiteDimensional

theorem ok_closed : IsClosed {w | F.OK w} := by
  have close (s : Set F.V) : IsClosed {p : F.Wt | supported p ⊆ s} := by
    have eq : {p : F.Wt | supported p ⊆ s} = ⋂ i ∈ sᶜ, {p | p i ≤ 0} := by
      ext p
      simp only [mem_ofPred_eq,mem_iInter,mem_compl_iff]
      exact ⟨fun h i hi => le_of_not_gt (fun hh => hi (h hh)),fun h i hi => by
        by_contra he; exact (h i he).not_gt hi⟩
    rw [eq]; exact isClosed_biInter (fun i _ => isClosed_le (continuous_apply i) continuous_const)
  have eq : {w : F.Duo | F.Valid (supported w.1) (supported w.2)} =
      ⋃ s : Set F.V, ⋃ t : Set F.V, ⋃ (_ : F.Valid s t),
        {w : F.Duo | supported w.1 ⊆ s ∧ supported w.2 ⊆ t} := by
    ext w
    simp only [mem_ofPred_eq,mem_iUnion]
    exact ⟨fun h => ⟨_,_,h,Subset.rfl,Subset.rfl⟩,fun ⟨_,_,h,hs,ht⟩ => h.sub F hs ht⟩
  have hv : IsClosed {w : F.Duo | F.Valid (supported w.1) (supported w.2)} := by
    rw [eq]
    exact isClosed_iUnion_of_finite fun s => isClosed_iUnion_of_finite fun t => isClosed_iUnion_of_finite fun _ =>
      ((close s).preimage continuous_fst).inter ((close t).preimage continuous_snd)
  exact (isClosed_Ici.preimage continuous_fst).inter ((isClosed_Ici.preimage continuous_snd).inter hv)

instance : CompactSpace F.D := by
  change CompactSpace ↥{w | F.Full w}
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_Icc (a := (0 : F.Duo)) (b := (1,1))).of_isClosed_subset
    (F.ok_closed.inter (isClosed_eq F.mass_cont continuous_const))
  rintro w ⟨hw,he⟩
  have hu : 0 ≤ w.1+w.2 := add_nonneg hw.1 hw.2.1
  have hp (i) : w.1 i + w.2 i ≤ 1 := (F.le_cost _ hu i).trans_eq he
  exact ⟨⟨hw.1,hw.2.1⟩,⟨fun i => (le_add_of_nonneg_right (hw.2.1 i)).trans (hp i),
    fun i => (le_add_of_nonneg_left (hw.1 i)).trans (hp i)⟩⟩

def complex : AbstractSimplicialComplex F.V where
  faces := {u | u.Nonempty ∧ ∃ s t, F.Valid s t ∧ (↑u : Set F.V) ⊆ s ∪ t}
  isRelLowerSet_faces := by
    rintro _ ⟨ha,s,t,hv,hs⟩
    exact ⟨ha,fun _ h hn => ⟨hn,s,t,hv,fun _ hi => hs (h hi)⟩⟩
  singleton_mem a := by
    refine ⟨Finset.singleton_nonempty _,{a},∅,F.singleton a,by simp⟩

def bary (w : F.D) : F.complex.Realization := by
  classical
  let x : F.V →₀ ℝ := Finsupp.equivFunOnFinite.symm (F.unsigned w.val)
  have he (i) : x i = w.val.1 i + w.val.2 i := rfl
  have nn (i) : 0 ≤ x i := add_nonneg (w.property.1.1 i) (w.property.1.2.1 i)
  have hu : x.sum (fun _ r => r) = 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact w.property.2
  refine ⟨x,mem_realization_iff.mpr ⟨x.support,?_,?_⟩⟩
  · refine ⟨Finsupp.support_nonempty_iff.mpr (by intro h; simp [h] at hu),_,_,w.property.1.2.2,?_⟩
    intro i hi
    have e := (nn i).lt_of_ne' (Finsupp.mem_support_iff.mp hi)
    rw [he] at e
    change 0 < w.val.1 i ∨ 0 < w.val.2 i
    by_contra! hh
    linarith [hh.1,hh.2]
  let _ : DecidableEq F.V := Classical.decEq _
  rw [Finset.coe_image,mem_standardSimplex_iff]
  exact ⟨nn,hu,Finset.Subset.rfl⟩

theorem bary_cont : Continuous F.bary :=
  (F.complex.isClosedEmbedding_realization_coe (Set.toFinite _)).isEmbedding.isInducing.continuous_iff.mpr
    (F.unsigned_cont.comp continuous_subtype_val)

theorem bary_onto : Function.Surjective F.bary := by
  classical
  intro x
  obtain ⟨_,s,t,hv,hs⟩ := F.complex.support_mem x
  let p (i : F.V) := if i ∈ s then x.val i else 0
  let q (i : F.V) := if i ∈ s then 0 else x.val i
  have he : F.unsigned (p,q) = x.val := funext fun i => by
    change p i + q i = x.val i
    unfold p q; split_ifs <;> simp
  have nn (i) := Realization.nonneg F.complex x i
  have ok : F.OK (p,q) := by
    refine ⟨fun i => ?_,fun i => ?_,hv.sub F ?_ ?_⟩
    · change 0 ≤ p i; unfold p; split_ifs <;> simp [nn]
    · change 0 ≤ q i; unfold q; split_ifs <;> simp [nn]
    · intro i hi; by_contra h; simp [supported,p,h] at hi
    · intro i hi
      by_cases h : i ∈ s
      · simp [supported,q,h] at hi
      have hh : 0 < x.val i := by simpa [supported,q,h] using hi
      exact (hs (Finsupp.mem_support_iff.mpr hh.ne')).resolve_left h
  have hm : F.mass (p,q) = 1 := by
    change F.cost (F.unsigned (p,q)) = 1; rw [he]
    change (∑ i, x.val i) = 1
    rw [← Finsupp.sum_fintype _ (fun _ r => r) (fun _ => rfl)]
    exact Realization.sum_eq_one _ _
  exact ⟨⟨(p,q),ok,hm⟩,F.complex.injective_realization_coe he⟩

theorem bary_eq (w z : F.D) : F.bary w = F.bary z ↔ w = z ∨ w = F.back z := by
  constructor
  · intro he
    have := congrArg (fun a : F.complex.Realization => (a.val : F.Wt)) he
    exact (F.unsigned_inj w.property z.property this).imp Subtype.ext Subtype.ext
  · rintro (rfl|rfl)
    · rfl
    exact F.complex.injective_realization_coe (F.unsigned_swap _)


variable {d : ℕ} (F : Frame (Fin (d+1) → ℝ))
def vec (w : F.Duo) := WithLp.toLp 2 (F.output w)
theorem vec_ne (w : F.D) : F.vec w.val ≠ 0 := fun h => w.property.nonzero F (congrArg WithLp.ofLp h)
def ray (w : F.D) : Sphere d :=
  ⟨normalize (F.vec w.val),by simpa using norm_normalize (F.vec_ne w)⟩
theorem ray_cont : Continuous F.ray := by
  have hv : Continuous (fun w : F.D => F.vec w.val) :=
    (show Continuous (WithLp.toLp 2 : (Fin (d+1) → ℝ) → _) by fun_prop).comp (F.output_cont.comp continuous_subtype_val)
  exact ((hv.norm.inv₀ (fun w => norm_ne_zero_iff.mpr (F.vec_ne w))).smul hv).subtype_mk _
theorem ray_swap (w : F.D) : F.ray (F.back w) = -F.ray w := by
  apply Subtype.ext
  change normalize (WithLp.toLp 2 (F.output w.val.swap)) = -normalize (F.vec w.val)
  rw [output_swap]; exact normalize_neg _

theorem ray_inj : Function.Injective F.ray := by
  intro w z e
  let r := ‖F.vec w.val‖⁻¹
  let s := ‖F.vec z.val‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr (F.vec_ne w))
  have hs : 0 < s := inv_pos.mpr (norm_pos_iff.mpr (F.vec_ne z))
  have eq : r • F.output w.val = s • F.output z.val := congrArg (fun x : Sphere d => WithLp.ofLp x.val) e
  have le (w z : F.D) (r s : ℝ) (hs : 0 < s) (eq : r • F.output w.val = s • F.output z.val) : r ≤ s := by
    obtain ⟨f,hf,he⟩ := w.property.active F
    have h := congrArg f eq
    rw [map_smul,map_smul,he,smul_eq_mul,smul_eq_mul,mul_one] at h
    rw [h]
    exact mul_le_of_le_one_right hs.le (F.evaluation (z.property.law F) f hf).1
  rw [← le_antisymm (le w z r s hs eq) (le z w s r hr eq.symm)] at eq
  exact Subtype.ext (F.output_inj w.property z.property (smul_right_injective _ hr.ne' eq))

theorem ray_onto : Function.Surjective F.ray := by
  intro x
  have norm : ‖x.val‖ = 1 := by simp
  obtain ⟨t,ht,hx,f,hf,he⟩ := F.reach (WithLp.ofLp x.val) (by
    intro hz; have : x.val = 0 := congrArg (WithLp.toLp 2) hz
    simp [this] at norm)
  obtain ⟨w,hw,he⟩ := F.solve hx hf he
  refine ⟨⟨w,hw⟩,Subtype.ext ?_⟩
  change normalize (WithLp.toLp 2 (F.output w)) = x.val
  rw [he]
  exact (normalize_smul_of_pos ht x.val).trans (normalize_eq_self_of_norm_eq_one norm)

theorem triangulation : Nonempty (F.complex.Realization ≃ₜ RP d) := by
  apply Exchange.same_fibers F.bary (fun x => projection d (F.ray x)) F.bary_cont
    ((projection d).continuous.comp F.ray_cont) F.bary_onto ((projectiveDoubleCover d).onto.comp F.ray_onto)
  intro w z
  rw [bary_eq]
  constructor
  · rintro (rfl|rfl)
    · rfl
    rw [ray_swap]; exact (projectiveDoubleCover d).deck _
  intro h
  rcases (projectiveDoubleCover d).fiber _ _ h with he|he
  · exact Or.inl (F.ray_inj he)
  exact Or.inr (F.ray_inj (he.trans (F.ray_swap _).symm))


end Frame

/-- Lemma 16. The count in the conclusion uses the actual extreme points of P. -/
theorem polytope_quotient (d : ℕ) (P : Set (Fin (d+1) → ℝ)) (hc : IsCompact P) (hv : Convex ℝ P)
    (hf : (vertices P).Finite) (ho : 0 ∈ interior P) (sym : ∀ x ∈ P, -x ∈ P) (sep : Separated P) :
    ∃ (V : Type) (_ : Fintype V) (K : AbstractSimplicialComplex V),
      Nonempty (K.Realization ≃ₜ RP d) ∧ 2*Fintype.card V = (vertices P).ncard := by
  obtain ⟨F,hF⟩ := frame hc hv hf ho sym sep
  exact ⟨F.V,inferInstance,F.complex,F.triangulation,hF⟩
end TopologicalFLM.Radial
