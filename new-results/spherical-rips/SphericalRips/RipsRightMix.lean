import SphericalRips.RipsRightMerge

/-!
# Straight segments between non-merging laws

Manuscript, proof of Lemma `lem:compare`: *follow this homotopy by the straight interpolation
from that map to its composite with `J`, which stays in laws of diameter at most `max(b, s') < r`*.
In the non-merging law spaces `B'_N` the straight segment from `μ` to `ν` is the law
`(1 - u) μ + u ν` whose atoms are those of `μ` and of `ν`, kept apart (`mixB`): on labeled
representatives it concatenates the labels and scales the weights. The concatenation is defined
only when every label of the first tuple is compatible with every label of the second
(`CrossOK`), and the key of the result depends only on the keys of the two laws. Hence the mixture
descends to the set `mixDom` of pairs of laws having compatible representatives: the projection
from the compact set of compatible labeled pairs onto `mixDom` is a closed map, hence a quotient
map (`isQuotientMap_mixProj`), and `mixB : C(mixDom, B'_{N₁+N₂})` is continuous. Its ends are the
two laws (`key_mixB_zero`, `key_mixB_one`), as keys.
-/

noncomputable section

open Finset Topology unitInterval
open scoped RealInnerProductSpace

namespace SphericalRips.Law

variable {m N₁ N₂ : ℕ} {β₁ β₂ β' : ℝ}

/-- Every label of the first tuple is compatible with every label of the second at `-β'`. -/
def CrossOK (β' : ℝ) (x : Fin N₁ → Eu m) (y : Fin N₂ → Eu m) : Prop :=
  ∀ i j, -β' ≤ ⟪x i, y j⟫

/-- The concatenation of two weighted tuples with weights `1 - u` and `u`. -/
def concatZ (u : I) (z₁ : (Fin N₁ → Eu m) × (Fin N₁ → ℝ))
    (z₂ : (Fin N₂ → Eu m) × (Fin N₂ → ℝ)) : (Fin (N₁ + N₂) → Eu m) × (Fin (N₁ + N₂) → ℝ) :=
  (Fin.append z₁.1 z₂.1, Fin.append (fun i => (1 - (u : ℝ)) * z₁.2 i) (fun j => (u : ℝ) * z₂.2 j))

theorem concatZ_mem (h₁ : β₁ ≤ β') (h₂ : β₂ ≤ β') (u : I) (z₁ : BalLab m N₁ β₁ fun _ => True)
    (z₂ : BalLab m N₂ β₂ fun _ => True) (hc : CrossOK β' z₁.1.1 z₂.1.1) :
    concatZ u z₁.1 z₂.1 ∈ balLab m (N₁ + N₂) β' fun _ => True := by
  have hu0 : 0 ≤ (u : ℝ) := u.2.1
  have hu1 : 0 ≤ 1 - (u : ℝ) := by linarith [u.2.2]
  refine ⟨⟨fun i => ?_, fun i j hij => ?_⟩, trivial, fun i => ?_, fun i hi => absurd (mem_univ i)
    hi, ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simpa [concatZ] using z₁.2.1.1 i
    · simpa [concatZ] using z₂.2.1.1 j
  · revert hij
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro hij
    · have hij' : i ≠ j := fun h => hij (by rw [h])
      simpa [concatZ] using (z₁.2.1.2 i j hij').trans' (by linarith)
    · simpa [concatZ] using hc i j
    · simpa [concatZ, real_inner_comm] using hc j i
    · have hij' : i ≠ j := fun h => hij (by rw [h])
      simpa [concatZ] using (z₂.2.1.2 i j hij').trans' (by linarith)
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simpa [concatZ] using mul_nonneg hu1 (z₁.2.2.2.1 i)
    · simpa [concatZ] using mul_nonneg hu0 (z₂.2.2.2.1 j)
  · have e1 := z₁.2.2.2.2.2.1
    have e2 := z₂.2.2.2.2.2.1
    simp only [concatZ, Fin.sum_univ_add, Fin.append_left, Fin.append_right, ← mul_sum] at e1 e2 ⊢
    rw [e1, e2]; ring
  · have e1 := z₁.2.2.2.2.2.2
    have e2 := z₂.2.2.2.2.2.2
    simp only [concatZ, Fin.sum_univ_add, Fin.append_left, Fin.append_right, mul_smul,
      ← smul_sum] at e1 e2 ⊢
    rw [e1, e2, smul_zero, smul_zero, add_zero]

/-- The weighted sums of a concatenation. -/
theorem sum_concatZ (u : I) (z₁ : (Fin N₁ → Eu m) × (Fin N₁ → ℝ))
    (z₂ : (Fin N₂ → Eu m) × (Fin N₂ → ℝ)) (f : Eu m × ℝ → ℝ) :
    ∑ i, (concatZ u z₁ z₂).2 i * f ((concatZ u z₁ z₂).1 i, (concatZ u z₁ z₂).2 i) =
      ∑ i, (1 - (u : ℝ)) * z₁.2 i * f (z₁.1 i, (1 - (u : ℝ)) * z₁.2 i) +
        ∑ j, (u : ℝ) * z₂.2 j * f (z₂.1 j, (u : ℝ) * z₂.2 j) := by
  simp only [concatZ, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- The key of a concatenation depends only on the keys of the two tuples. -/
theorem lawKey_concatZ (u : I) {z₁ : (Fin N₁ → Eu m) × (Fin N₁ → ℝ)}
    {z₂ : (Fin N₂ → Eu m) × (Fin N₂ → ℝ)} {z₁' : (Fin N₁ → Eu m) × (Fin N₁ → ℝ)}
    {z₂' : (Fin N₂ → Eu m) × (Fin N₂ → ℝ)} (h₁ : lawKey z₁ = lawKey z₁')
    (h₂ : lawKey z₂ = lawKey z₂') : lawKey (concatZ u z₁ z₂) = lawKey (concatZ u z₁' z₂') := by
  refine lawKey_eq_of_lawFun_eq fun f => ?_
  rw [sum_concatZ, sum_concatZ,
    sum_key_eq h₁ (fun a => (1 - (u : ℝ)) * a.2 * f (a.1, (1 - (u : ℝ)) * a.2))
      (fun x => by simp),
    sum_key_eq h₂ (fun a => (u : ℝ) * a.2 * f (a.1, (u : ℝ) * a.2)) (fun x => by simp)]

/-- At `u = 0` the concatenation has the key of the first tuple. -/
theorem lawKey_concatZ_zero (z₁ : (Fin N₁ → Eu m) × (Fin N₁ → ℝ))
    (z₂ : (Fin N₂ → Eu m) × (Fin N₂ → ℝ)) : lawKey (concatZ 0 z₁ z₂) = lawKey z₁ := by
  refine multiset_eq_of_sum_eq (fun a ha => ?_) (fun a ha => ?_) fun f => ?_
  · obtain ⟨i, rfl, hi⟩ := mem_lawKey.mp ha; exact hi
  · obtain ⟨i, rfl, hi⟩ := mem_lawKey.mp ha; exact hi
  · rw [← sum_eq_lawKey, ← sum_eq_lawKey, sum_concatZ]
    simp

/-- At `u = 1` the concatenation has the key of the second tuple. -/
theorem lawKey_concatZ_one (z₁ : (Fin N₁ → Eu m) × (Fin N₁ → ℝ))
    (z₂ : (Fin N₂ → Eu m) × (Fin N₂ → ℝ)) : lawKey (concatZ 1 z₁ z₂) = lawKey z₂ := by
  refine multiset_eq_of_sum_eq (fun a ha => ?_) (fun a ha => ?_) fun f => ?_
  · obtain ⟨i, rfl, hi⟩ := mem_lawKey.mp ha; exact hi
  · obtain ⟨i, rfl, hi⟩ := mem_lawKey.mp ha; exact hi
  · rw [← sum_eq_lawKey, ← sum_eq_lawKey, sum_concatZ]
    simp

/-! ## The mixture on the non-merging law spaces -/

variable (β₁ β₂ β' N₁ N₂ m)

/-- Compatible pairs of labeled balanced tuples, with a time. -/
def mixRep : Set (I × (BalLab m N₁ β₁ fun _ => True) × (BalLab m N₂ β₂ fun _ => True)) :=
  {w | CrossOK β' w.2.1.1.1 w.2.2.1.1}

/-- The projection of compatible labeled pairs to pairs of laws. -/
def mixProjFun (w : mixRep m N₁ N₂ β₁ β₂ β') :
    I × (BLaw m N₁ β₁ fun _ => True) × (BLaw m N₂ β₂ fun _ => True) :=
  (w.1.1, BLaw.mk w.1.2.1, BLaw.mk w.1.2.2)

/-- **The domain of the mixture**: times and pairs of laws with compatible representatives. -/
def mixDom : Set (I × (BLaw m N₁ β₁ fun _ => True) × (BLaw m N₂ β₂ fun _ => True)) :=
  Set.range (mixProjFun m N₁ N₂ β₁ β₂ β')

variable {β₁ β₂ β' N₁ N₂ m}

theorem continuous_mixProjFun : Continuous (mixProjFun m N₁ N₂ β₁ β₂ β') :=
  (continuous_fst.comp continuous_subtype_val).prodMk
    ((BLaw.continuous_mk.comp
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk
      (BLaw.continuous_mk.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))

/-- The projection onto `mixDom`. -/
def mixProj : C(mixRep m N₁ N₂ β₁ β₂ β', mixDom m N₁ N₂ β₁ β₂ β') :=
  ⟨fun w => ⟨mixProjFun m N₁ N₂ β₁ β₂ β' w, w, rfl⟩, continuous_mixProjFun.subtype_mk _⟩

theorem isClosed_mixRep :
    IsClosed (mixRep m N₁ N₂ β₁ β₂ β') := by
  have : mixRep m N₁ N₂ β₁ β₂ β' = ⋂ i, ⋂ j,
      {w : I × (BalLab m N₁ β₁ fun _ => True) × (BalLab m N₂ β₂ fun _ => True) |
        -β' ≤ ⟪w.2.1.1.1 i, w.2.2.1.1 j⟫} := by
    ext w; simp [mixRep, CrossOK]
  rw [this]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le continuous_const
    (by fun_prop)

theorem isQuotientMap_mixProj (hβ₁ : BandParam m β₁) (hβ₂ : BandParam m β₂) :
    Topology.IsQuotientMap (mixProj (m := m) (N₁ := N₁) (N₂ := N₂) (β₁ := β₁) (β₂ := β₂)
      (β' := β')) := by
  have : CompactSpace (BalLab m N₁ β₁ fun _ => True) :=
    isCompact_iff_compactSpace.mp (isCompact_balLab hβ₁ (cClosed_true _ hβ₁))
  have : CompactSpace (BalLab m N₂ β₂ fun _ => True) :=
    isCompact_iff_compactSpace.mp (isCompact_balLab hβ₂ (cClosed_true _ hβ₂))
  have : CompactSpace (mixRep m N₁ N₂ β₁ β₂ β') :=
    isCompact_iff_compactSpace.mp isClosed_mixRep.isCompact
  refine IsClosedMap.isQuotientMap (mixProj.continuous.isClosedMap) mixProj.continuous ?_
  rintro ⟨_, w, rfl⟩
  exact ⟨w, rfl⟩

/-- The mixture on labeled representatives. -/
def mixLab (h₁ : β₁ ≤ β') (h₂ : β₂ ≤ β') :
    C(mixRep m N₁ N₂ β₁ β₂ β', BLaw m (N₁ + N₂) β' fun _ => True) :=
  ⟨fun w => BLaw.mk ⟨concatZ w.1.1 w.1.2.1.1 w.1.2.2.1,
    concatZ_mem h₁ h₂ w.1.1 w.1.2.1 w.1.2.2 w.2⟩, by
    refine BLaw.continuous_mk.comp (Continuous.subtype_mk ?_ _)
    simp only [concatZ]
    refine Continuous.prodMk ?_ ?_
    · exact continuous_pi fun i => by
        refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp only [Fin.append_left,
          Fin.append_right] <;> fun_prop
    · exact continuous_pi fun i => by
        refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp only [Fin.append_left,
          Fin.append_right] <;> fun_prop⟩

theorem mixLab_factors (h₁ : β₁ ≤ β') (h₂ : β₂ ≤ β') :
    Function.FactorsThrough (mixLab (m := m) (N₁ := N₁) (N₂ := N₂) h₁ h₂) mixProj := by
  intro w w' h
  have h' := congrArg Subtype.val h
  simp only [mixProj, ContinuousMap.coe_mk, mixProjFun, Prod.mk.injEq] at h'
  obtain ⟨hu, hz₁, hz₂⟩ := h'
  refine BLaw.mk_eq_mk_iff.mpr ?_
  change lawKey (concatZ w.1.1 w.1.2.1.1 w.1.2.2.1) =
    lawKey (concatZ w'.1.1 w'.1.2.1.1 w'.1.2.2.1)
  rw [hu]
  exact lawKey_concatZ _ (BLaw.mk_eq_mk_iff.mp hz₁) (BLaw.mk_eq_mk_iff.mp hz₂)

/-- **The mixture** `(u, μ, ν) ↦ (1 - u) μ + u ν` on the non-merging law spaces. -/
def mixB (hβ₁ : BandParam m β₁) (hβ₂ : BandParam m β₂) (h₁ : β₁ ≤ β') (h₂ : β₂ ≤ β') :
    C(mixDom m N₁ N₂ β₁ β₂ β', BLaw m (N₁ + N₂) β' fun _ => True) :=
  (isQuotientMap_mixProj hβ₁ hβ₂).lift (mixLab h₁ h₂) (mixLab_factors h₁ h₂)

theorem mixB_mk (hβ₁ : BandParam m β₁) (hβ₂ : BandParam m β₂) (h₁ : β₁ ≤ β') (h₂ : β₂ ≤ β')
    (w : mixRep m N₁ N₂ β₁ β₂ β') :
    mixB hβ₁ hβ₂ h₁ h₂ (mixProj w) = mixLab h₁ h₂ w :=
  congrArg (fun F : C(mixRep m N₁ N₂ β₁ β₂ β', BLaw m (N₁ + N₂) β' fun _ => True) => F w)
    ((isQuotientMap_mixProj (β' := β') hβ₁ hβ₂).lift_comp (mixLab h₁ h₂) (mixLab_factors h₁ h₂))

theorem key_mixB_zero (hβ₁ : BandParam m β₁) (hβ₂ : BandParam m β₂) (h₁ : β₁ ≤ β')
    (h₂ : β₂ ≤ β') (q : mixDom m N₁ N₂ β₁ β₂ β') (hq : q.1.1 = 0) :
    (mixB hβ₁ hβ₂ h₁ h₂ q).key = q.1.2.1.key := by
  obtain ⟨_, w, rfl⟩ := q
  have e : (⟨mixProjFun m N₁ N₂ β₁ β₂ β' w, w, rfl⟩ : mixDom m N₁ N₂ β₁ β₂ β') = mixProj w := rfl
  rw [e, mixB_mk]
  change lawKey (concatZ w.1.1 w.1.2.1.1 w.1.2.2.1) = lawKey w.1.2.1.1
  have hq' : w.1.1 = 0 := hq
  rw [hq', lawKey_concatZ_zero]

theorem key_mixB_one (hβ₁ : BandParam m β₁) (hβ₂ : BandParam m β₂) (h₁ : β₁ ≤ β')
    (h₂ : β₂ ≤ β') (q : mixDom m N₁ N₂ β₁ β₂ β') (hq : q.1.1 = 1) :
    (mixB hβ₁ hβ₂ h₁ h₂ q).key = q.1.2.2.key := by
  obtain ⟨_, w, rfl⟩ := q
  have e : (⟨mixProjFun m N₁ N₂ β₁ β₂ β' w, w, rfl⟩ : mixDom m N₁ N₂ β₁ β₂ β') = mixProj w := rfl
  rw [e, mixB_mk]
  change lawKey (concatZ w.1.1 w.1.2.1.1 w.1.2.2.1) = lawKey w.1.2.2.1
  have hq' : w.1.1 = 1 := hq
  rw [hq', lawKey_concatZ_one]

theorem mem_mixDom {u : I} {z₁ : BalLab m N₁ β₁ fun _ => True}
    {z₂ : BalLab m N₂ β₂ fun _ => True} (hc : CrossOK β' z₁.1.1 z₂.1.1) :
    (u, BLaw.mk z₁, BLaw.mk z₂) ∈ mixDom m N₁ N₂ β₁ β₂ β' :=
  ⟨⟨(u, z₁, z₂), hc⟩, rfl⟩

end SphericalRips.Law
