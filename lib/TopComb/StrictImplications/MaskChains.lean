module

public import TopComb.CohenMacaulay.Homology
public import TopComb.StrictImplications.MaskCertificates

/-!
# Certificates for the vanishing of the integral homology

A chain of a complex with the vertices `0, …, n - 1` is given by a list of pairs of the bit mask of
a face and an integer. A certificate for the vanishing of the reduced integral homology is a list
that assigns to faces `s` a chain `h s` such that `∂ (h s) + h (∂ s) = s` holds for all faces,
including the empty face. This is verified by
`TopComb.StrictImplications.checkContractionAt`, and
`TopComb.StrictImplications.isAcyclicBelow_ofMasks` is the conclusion.
-/

@[expose] public section

open Finset Finsupp PreAbstractSimplicialComplex TauCeti TauCeti.PreAbstractSimplicialComplex

namespace TopComb.StrictImplications

open SetChain

variable {n : ℕ} {G : List ℕ}

/-- The chain given by a list of masks with coefficients. -/
noncomputable def toChain (n : ℕ) (c : List (ℕ × ℤ)) : Finset (Fin n) →₀ ℤ :=
  (c.map fun p => single (maskFace n p.1) p.2).sum

/-- The number of the digits `1` of `m` in the positions below `k`. -/
def digitCount (k m : ℕ) : ℕ := ((List.range k).filter m.testBit).length

/-- The list for the boundary of the face with the mask `m`. -/
def bdMask (n m : ℕ) : List (ℕ × ℤ) :=
  ((List.range n).filter m.testBit).map fun v =>
    (m ^^^ 2 ^ v, if digitCount v m % 2 = 0 then 1 else -1)

/-- The list for the image of a chain under the linear extension of `f`. -/
def bindChain (f : ℕ → List (ℕ × ℤ)) (c : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  c.flatMap fun p => (f p.1).map fun q => (q.1, p.2 * q.2)

/-- The test that all coefficients of the chain are zero. -/
def cancels (c : List (ℕ × ℤ)) : Bool :=
  c.all fun p => ((c.filter fun q => q.1.beq p.1).map Prod.snd).sum == 0

/-- The test that `m` is the mask of a face, or zero. -/
def isFaceMask (n : ℕ) (G : List ℕ) (m : ℕ) : Bool :=
  decide (m < 2 ^ n) && (m == 0 || G.any fun g => m &&& g == m)

/-- The chain that a certificate assigns to a mask. -/
def certChain (cert : List (ℕ × List (ℕ × ℤ))) (m : ℕ) : List (ℕ × ℤ) :=
  (cert.lookup m).getD []

/-- The test for a certificate at the mask `m`: if `m` belongs to a face `s`, then the chain `h s`
is supported on faces with one more vertex, and `∂ (h s) + h (∂ s) - s = 0`. -/
def checkContractionAt (n : ℕ) (G : List ℕ) (cert : List (ℕ × List (ℕ × ℤ))) (m : ℕ) : Bool :=
  !isFaceMask n G m ||
    ((certChain cert m).all (fun p =>
        isFaceMask n G p.1 && digitCount n p.1 == digitCount n m + 1) &&
      cancels (bindChain (bdMask n) (certChain cert m) ++
        ((m, -1) :: bindChain (certChain cert) (bdMask n m))))

/-- The test for a certificate at the masks `a, …, a + k - 1`. -/
def checkContraction (n : ℕ) (G : List ℕ) (cert : List (ℕ × List (ℕ × ℤ))) (a k : ℕ) : Bool :=
  (List.range k).all fun m => checkContractionAt n G cert (a + m)

/-! ### Masks and chains -/

theorem exists_maskFace_eq (s : Finset (Fin n)) : ∃ m < 2 ^ n, maskFace n m = s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by positivity, by ext; simp⟩
  | insert x s _ ih =>
    obtain ⟨m, hm, rfl⟩ := ih
    exact ⟨m ||| 2 ^ (x : ℕ), Nat.or_lt_two_pow hm (Nat.pow_lt_pow_right one_lt_two x.2),
      maskFace_or_two_pow m x⟩

theorem card_filter_lt_maskFace {k m : ℕ} (hk : k ≤ n) :
    ((maskFace n m).filter fun x : Fin n => (x : ℕ) < k).card = digitCount k m := by
  rw [digitCount, ← List.toFinset_card_of_nodup (List.nodup_range.filter _),
    ← card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [mem_map, mem_filter, mem_maskFace, Fin.valEmbedding_apply, List.mem_toFinset,
    List.mem_filter, List.mem_range]
  exact ⟨fun ⟨y, ⟨hy, hyk⟩, e⟩ => e ▸ ⟨hyk, hy⟩,
    fun ⟨hx, hm⟩ => ⟨⟨x, hx.trans_le hk⟩, ⟨hm, hx⟩, rfl⟩⟩

theorem card_maskFace (m : ℕ) : (maskFace n m).card = digitCount n m := by
  rw [← card_filter_lt_maskFace le_rfl, filter_true_of_mem fun (x : Fin n) _ => x.2]

theorem toChain_nil : toChain n [] = 0 := rfl

theorem toChain_cons (p : ℕ × ℤ) (c : List (ℕ × ℤ)) :
    toChain n (p :: c) = single (maskFace n p.1) p.2 + toChain n c := by
  simp [toChain]

theorem toChain_append (c c' : List (ℕ × ℤ)) :
    toChain n (c ++ c') = toChain n c + toChain n c' := by
  simp [toChain]

theorem toChain_map_mul (a : ℤ) (c : List (ℕ × ℤ)) :
    toChain n (c.map fun q => (q.1, a * q.2)) = a • toChain n c := by
  induction c with
  | nil => simp [toChain_nil]
  | cons q c ih => rw [List.map_cons, toChain_cons, toChain_cons, ih, smul_add, smul_single,
      smul_eq_mul]

/-- The linear extension of a map given by lists. -/
theorem linearCombination_toChain {h : Finset (Fin n) → Finset (Fin n) →₀ ℤ}
    {f : ℕ → List (ℕ × ℤ)} {c : List (ℕ × ℤ)}
    (hf : ∀ p ∈ c, h (maskFace n p.1) = toChain n (f p.1)) :
    linearCombination ℤ h (toChain n c) = toChain n (bindChain f c) := by
  induction c with
  | nil => simp [toChain_nil, bindChain]
  | cons p c ih =>
    rw [toChain_cons, map_add, ih fun q hq => hf q (List.mem_cons_of_mem _ hq),
      linearCombination_single, hf p List.mem_cons_self,
      show bindChain f (p :: c) = ((f p.1).map fun q => (q.1, p.2 * q.2)) ++ bindChain f c from
        List.flatMap_cons, toChain_append, toChain_map_mul]

theorem toChain_bdMask (m : ℕ) : toChain n (bdMask n m) = bdFace ℤ (maskFace n m) := by
  have hsum : ∀ f : ℕ → Finset (Fin n) →₀ ℤ, ((List.range n).filter m.testBit |>.map f).sum =
      ∑ x ∈ maskFace n m, f x := fun f => by
    rw [← List.sum_toFinset f (List.nodup_range.filter _)]
    refine Eq.trans ?_ (sum_map (maskFace n m) Fin.valEmbedding f)
    refine sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, mem_map, mem_maskFace,
      Fin.valEmbedding_apply]
    exact ⟨fun ⟨hx, hm⟩ => ⟨⟨x, hx⟩, hm, rfl⟩, fun ⟨y, hy, e⟩ => e ▸ ⟨y.2, hy⟩⟩
  rw [toChain, bdMask, List.map_map, bdFace]
  refine (hsum _).trans (sum_congr rfl fun x hx => ?_)
  change single (maskFace n (m ^^^ 2 ^ (x : ℕ))) _ = _
  rw [maskFace_xor_two_pow x (mem_maskFace.1 hx), smul_single, smul_eq_mul, mul_one, sgn, pos]
  congr 1
  have hc : ((maskFace n m).filter fun y => y < x).card = digitCount x m :=
    card_filter_lt_maskFace x.2.le
  rw [hc]
  change (if digitCount x m % 2 = 0 then (1 : ℤ) else -1) = _
  split_ifs with h₀
  · rw [Even.neg_one_pow (Nat.even_iff.2 h₀)]
  · rw [Odd.neg_one_pow (Nat.odd_iff.2 (by omega))]

theorem toChain_eq_zero {c : List (ℕ × ℤ)} (h : cancels c = true) : toChain n c = 0 := by
  let d : ℕ →₀ ℤ := (c.map fun p => single p.1 p.2).sum
  have hd : ∀ (l : List (ℕ × ℤ)) (m : ℕ), (l.map fun p => single p.1 p.2 : List (ℕ →₀ ℤ)).sum m =
      ((l.filter fun q => q.1.beq m).map Prod.snd).sum := by
    intro l m
    induction l with
    | nil => rfl
    | cons p l ih =>
      rw [List.map_cons, List.sum_cons, Finsupp.add_apply, ih, List.filter_cons, single_apply]
      by_cases hp : p.1 = m <;> simp [hp]
  have h₀ : d = 0 := by
    ext m
    change (c.map fun p => single p.1 p.2 : List (ℕ →₀ ℤ)).sum m = 0
    rw [hd]
    by_cases hm : ∃ p ∈ c, p.1 = m
    · obtain ⟨p, hp, rfl⟩ := hm
      simpa using List.all_eq_true.1 h p hp
    · push Not at hm
      rw [List.filter_eq_nil_iff.2 fun p hp => by simpa using hm p hp]
      rfl
  have h₁ : toChain n c = d.mapDomain (maskFace n) := by
    change _ = Finsupp.mapDomain.addMonoidHom (maskFace n) _
    rw [map_list_sum, List.map_map, toChain]
    refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
    exact (mapDomain_single).symm
  rw [h₁, h₀, mapDomain_zero]

/-! ### The conclusion -/

theorem isFaceMask_iff {m : ℕ} : isFaceMask n G m = true ↔
    m < 2 ^ n ∧ maskFace n m ∈ augFaces (ofMasks n G) := by
  rw [isFaceMask, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun hm => ?_
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
  have h₀ : maskFace n m = ∅ ↔ m = 0 := by
    refine ⟨fun h => by_contra fun h' => (maskFace_nonempty h' hm).ne_empty h, ?_⟩
    rintro rfl
    ext
    simp
  rw [mem_augFaces, h₀, mem_ofMasks]
  by_cases hm₀ : m = 0
  · simp [hm₀]
  · simp only [hm₀, false_or, maskFace_nonempty hm₀ hm, true_and, maskFace_subset_maskFace_iff hm]

/-- The test can be done in several parts of `k` masks each. -/
theorem checkContractionAt_of_forall {cert : List (ℕ × List (ℕ × ℤ))} {k : ℕ} (hk : 0 < k) {m : ℕ}
    (h : checkContraction n G cert (k * (m / k)) k = true) :
    checkContractionAt n G cert m = true := by
  have := List.all_eq_true.1 h (m % k) (List.mem_range.2 (Nat.mod_lt m hk))
  rwa [Nat.div_add_mod] at this

/-- **Certificates for acyclic complexes.** If the certificate is accepted at all masks, all reduced
integral homology groups of the complex vanish. -/
theorem isAcyclicBelow_ofMasks {cert : List (ℕ × List (ℕ × ℤ))}
    (h : ∀ m < 2 ^ n, checkContractionAt n G cert m = true) (m : ℕ) :
    IsAcyclicBelow ℤ (ofMasks n G) m := by
  classical
  choose mask hmask using exists_maskFace_eq (n := n)
  have hinj : ∀ m < 2 ^ n, mask (maskFace n m) = m := fun m hm =>
    maskFace_injOn (hmask _).1 hm (hmask _).2
  have hcert : ∀ m, isFaceMask n G m = true →
      (∀ p ∈ certChain cert m, isFaceMask n G p.1 = true ∧
        digitCount n p.1 = digitCount n m + 1) ∧
      cancels (bindChain (bdMask n) (certChain cert m) ++
        ((m, -1) :: bindChain (certChain cert) (bdMask n m))) = true := fun m hm => by
    have hm' := h m (isFaceMask_iff.1 hm).1
    simpa [checkContractionAt, hm] using hm'
  let H : Finset (Fin n) → Finset (Fin n) →₀ ℤ := fun s => toChain n (certChain cert (mask s))
  have hH : ∀ m < 2 ^ n, H (maskFace n m) = toChain n (certChain cert m) := fun m hm => by
    change toChain n (certChain cert (mask (maskFace n m))) = _
    rw [hinj m hm]
  rw [isAcyclicBelow_iff]
  intro j _
  refine acyc_of_contraction (m := j + 1) (h := H) (fun s hs _ => ?_) (fun s hs _ => ?_)
    (Nat.lt_succ_self j)
  · obtain ⟨m, hm, rfl⟩ := exists_maskFace_eq s
    rw [hH m hm]
    have hall := (hcert m (isFaceMask_iff.2 ⟨hm, hs⟩)).1
    generalize certChain cert m = c at hall
    induction c with
    | nil => exact SetChain.supp_zero ℤ _ _
    | cons p c ih =>
      rw [toChain_cons]
      obtain ⟨hp, hpc⟩ := hall p List.mem_cons_self
      refine supp_add ℤ (Finsupp.single_mem_supported ℤ _ ⟨(isFaceMask_iff.1 hp).2, ?_⟩)
        (ih fun q hq => hall q (List.mem_cons_of_mem _ hq))
      rw [card_maskFace, card_maskFace, hpc]
  · obtain ⟨m, hm, rfl⟩ := exists_maskFace_eq s
    have hz := toChain_eq_zero (n := n) (hcert m (isFaceMask_iff.2 ⟨hm, hs⟩)).2
    rw [toChain_append, toChain_cons,
      ← linearCombination_toChain (h := bdFace ℤ) fun p _ => (toChain_bdMask p.1).symm,
      ← linearCombination_toChain (h := H) fun p hp => hH p.1 ?_, toChain_bdMask] at hz
    · rw [hH m hm, bd]
      rw [single_neg] at hz
      rw [eq_sub_iff_add_eq, ← sub_eq_zero, ← hz]
      abel
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp
      exact Nat.xor_lt_two_pow hm (Nat.pow_lt_pow_right one_lt_two
        (List.mem_range.1 (List.mem_filter.1 hv).1))

end TopComb.StrictImplications
