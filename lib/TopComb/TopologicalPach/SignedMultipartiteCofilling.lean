module

public import TopComb.TopologicalPach.SignedMultipartiteSlices

@[expose] public section

/-!
# Coefficient-independent cofilling by first-color slices

Choose a least-supported anchor slice in the first color. A primitive on the tail
is this slice; on a face containing a first-color vertex it is a primitive of the
difference of that vertex slice and the anchor slice, one degree lower. Induction
gives a support bound with a constant depending only on the number of colors.
-/

noncomputable section

open Finset TopComb.Expansion
open scoped Classical

namespace TopComb.TopologicalPach

variable {κ β K : Type*} [LinearOrder κ] [DecidableEq β] [Field K]
variable [LinearOrder (κ × β)] [Fintype κ] [Fintype β] [Nonempty β]
variable (hord : ∀ x y : κ × β, x.1 < y.1 → x < y)

omit [LinearOrder κ] [DecidableEq β] [LinearOrder (κ × β)] [Nonempty β] in
private theorem signedSupportOn_zeroFn (l : List κ) (k : ℕ) :
    signedSupportOn l k (0 : Finset (κ × β) → K) = 0 := by
  simp [signedSupportOn]

omit [LinearOrder κ] [DecidableEq β] [LinearOrder (κ × β)] [Nonempty β] in
private theorem signedSupportOn_zeroDegree (l : List κ) (φ : Finset (κ × β) → K) :
    signedSupportOn l 0 φ = if φ ∅ = 0 then 0 else 1 := by
  by_cases h : φ ∅ = 0 <;> simp [signedSupportOn,facesOn_zero,Finset.filter_singleton,h]

omit [LinearOrder κ] [DecidableEq β] [LinearOrder (κ × β)] [Fintype κ] [Fintype β] [Nonempty β] in
private theorem faceOn_nil_card {s : Finset (κ × β)} (hs : FaceOn [] s) : s.card = 0 := by
  rw [card_eq_zero]
  exact eq_empty_iff_forall_notMem.2 fun v hv => List.not_mem_nil (hs.2 _ hv)

omit [LinearOrder κ] [DecidableEq β] [LinearOrder (κ × β)] [Fintype κ] [Fintype β] [Nonempty β] in
private theorem faceOn_cons_tail {i : κ} {l : List κ} {s : Finset (κ × β)} (hs : FaceOn l s) :
    FaceOn (i::l) s :=
  ⟨hs.1,fun v hv => List.mem_cons_of_mem i (hs.2 v hv)⟩

omit [LinearOrder κ] [DecidableEq β] [LinearOrder (κ × β)] [Fintype κ] [Fintype β] [Nonempty β] in
private theorem faceOn_empty (l : List κ) : FaceOn l (∅ : Finset (κ × β)) :=
  ⟨by simp [multipartite],by simp⟩

omit [LinearOrder (κ × β)] [Fintype κ] [Fintype β] [Nonempty β] in
private theorem card_insert_color {i : κ} {l : List κ} (hi : i ∉ l)
    {s : Finset (κ × β)} (hs : FaceOn l s) (a : β) :
    (insert (i,a) s).card = s.card+1 := card_insert_of_notMem (hs.notMem hi a)

omit [LinearOrder κ] [DecidableEq β] [Fintype κ] [Fintype β] [Nonempty β] in
private theorem signedCobd_singleton (φ : Finset (κ × β) → K) (v : κ × β) :
    signedCobd K φ {v} = φ ∅ := by
  simp [signedCobd_apply,SetChain.sgn,SetChain.pos,Finset.filter_singleton]

include hord in
/-- Unnormalized support cofilling. The coefficient 2^r−1 is sufficient, where r is
the number of colors; the crucial divisor is the cardinality of the common color class. -/
theorem exists_signed_primitive_on {l : List κ} (hl : l.Pairwise (· < ·)) (k : ℕ)
    (φ : Finset (κ × β) → K)
    (hex : ∃ γ, ∀ s, FaceOn l s → s.card = k+1 → φ s = signedCobd K γ s) :
    ∃ ψ, (∀ s, FaceOn l s → s.card = k+1 → φ s = signedCobd K ψ s) ∧
      Fintype.card β * signedSupportOn l k ψ ≤ (2^l.length-1) * signedSupportOn l (k+1) φ := by
  classical
  induction l generalizing k φ with
  | nil =>
    exact ⟨0, fun s hs hc => by have := faceOn_nil_card hs; omega, by simp [signedSupportOn_zeroFn]⟩
  | cons i l ih =>
    have hl' := (List.pairwise_cons.1 hl).2
    have hi : i ∉ l := fun h => lt_irrefl _ ((List.pairwise_cons.1 hl).1 _ h)
    obtain ⟨γ,hγ⟩ := hex
    cases k with
    | zero =>
      refine ⟨γ,hγ,?_⟩
      have hslice (a : β) : signedSupportOn l 0 (signedSlice i a φ) =
          signedSupportOn (i::l) 0 γ := by
        rw [signedSupportOn_zeroDegree,signedSupportOn_zeroDegree]
        have ha := hγ (insert (i,a) ∅) ((faceOn_empty l).insertVertex hi a) (by simp)
        simpa [signedSlice,signedCobd_singleton] using congrArg (fun x : K => if x = 0 then 0 else 1) ha
      have hcard : Fintype.card β * signedSupportOn (i::l) 0 γ ≤ signedSupportOn (i::l) 1 φ := by
        rw [signedSupportOn_cons hi 0]
        simp_rw [hslice]
        simp
      exact hcard.trans (Nat.le_mul_of_pos_left _ (by
        have : 0 < 2^l.length := by positivity
        simp only [List.length_cons,pow_succ]
        omega))
    | succ k =>
      let A (a : β) := signedSlice i a φ
      obtain ⟨b,_,hb⟩ := exists_min_image (univ : Finset β) (fun a => signedSupportOn l (k+1) (A a)) univ_nonempty
      let P := A b
      have hPmin : Fintype.card β * signedSupportOn l (k+1) P ≤
          ∑ a : β, signedSupportOn l (k+1) (A a) := by
        rw [← Nat.nsmul_eq_mul,← card_univ,← sum_const]
        exact sum_le_sum fun a _ => hb a (mem_univ a)
      have hdiff (a : β) : ∃ η, ∀ s, FaceOn l s → s.card = k+1 →
          (P - A a) s = signedCobd K η s := by
        refine ⟨signedSlice i a γ - signedSlice i b γ, fun s hs hc => ?_⟩
        have hγa (v : β) : A v s = signedSlice i v (signedCobd K γ) s := by
          unfold A signedSlice
          exact hγ _ (hs.insertVertex hi v) (by rw [card_insert_color hi hs v,hc])
        change A b s - A a s = _
        rw [hγa b,hγa a,signedSlice_cobd hord hl b γ hs,signedSlice_cobd hord hl a γ hs,
          map_sub,Pi.sub_apply]
        ring
      choose Q hQ hQbound using fun a => ih hl' k (P - A a) (hdiff a)
      let ψ := assembleSigned i P Q
      refine ⟨ψ,?_,?_⟩
      · have hφclosed : IsSignedCocycle {s | FaceOn (i::l) s} (k+2) φ :=
          IsSignedCoboundary.isCocycle
            (fun s hs t ht => FaceOn.subset hs ht)
            ⟨γ,fun s hs hc => hγ s hs hc⟩
        intro s hs hc
        rcases hs.cases with htail | ⟨a,t,ht,rfl⟩
        · rw [show ψ = assembleSigned i P Q from rfl,signedCobd_assemble_tail hi P Q htail]
          have hz := hφclosed (insert (i,b) s) (htail.insertVertex hi b)
            (by rw [card_insert_color hi htail b,hc])
          have he := signedSlice_cobd hord hl b φ htail
          change signedCobd K φ (insert (i,b) s) = φ s - signedCobd K P s at he
          rw [hz] at he
          exact sub_eq_zero.mp he.symm
        · rw [card_insert_color hi ht a] at hc
          have htcard : t.card = k+1 := by omega
          rw [show ψ = assembleSigned i P Q from rfl,signedCobd_assemble_insert hord hl P Q a ht,
            ← hQ a t ht htcard]
          change A a t = P t - (P t - A a t)
          ring
      · rw [show ψ = assembleSigned i P Q from rfl,signedSupportOn_assemble hi]
        let T := ∑ a : β, signedSupportOn l (k+1) (A a)
        let L := 2^l.length-1
        have hsum : Fintype.card β * (∑ a : β, signedSupportOn l k (Q a)) ≤ L*(2*T) := by
          calc
            _ = ∑ a : β, Fintype.card β * signedSupportOn l k (Q a) := by rw [mul_sum]
            _ ≤ ∑ a : β, L * signedSupportOn l (k+1) (P - A a) :=
              sum_le_sum fun a _ => hQbound a
            _ ≤ ∑ a : β, L * (signedSupportOn l (k+1) P + signedSupportOn l (k+1) (A a)) :=
              sum_le_sum fun a _ => Nat.mul_le_mul_left _ (signedSupportOn_sub_le _ _ _ _)
            _ = L * (Fintype.card β * signedSupportOn l (k+1) P + T) := by
              rw [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
              rfl
            _ ≤ L*(2*T) := Nat.mul_le_mul_left _ (by dsimp [T]; omega)
        have hT : T ≤ signedSupportOn (i::l) (k+2) φ := by
          rw [show k+2 = (k+1)+1 by omega,signedSupportOn_cons hi]
          exact Nat.le_add_left _ _
        have hL : 2^(i::l).length-1 = 1+2*L := by
          simp only [List.length_cons,pow_succ,L]
          have : 0 < 2^l.length := by positivity
          omega
        rw [Nat.mul_add,hL]
        calc
          _ ≤ T + L*(2*T) := Nat.add_le_add hPmin hsum
          _ = (1+2*L)*T := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hT


include hord in
omit [Fintype κ] [Fintype β] in
/-- Every augmented signed cocycle below the top dimension of a colorful join
is a coboundary. This is the same first-color slicing induction as the cofilling bound. -/
theorem signedCohomologyVanishes_on {l : List κ} (hl : l.Pairwise (· < ·)) (k : ℕ)
    (hk : k < l.length) (φ : Finset (κ × β) → K)
    (hclosed : ∀ s, FaceOn l s → s.card = k+1 → signedCobd K φ s = 0) :
    ∃ ψ, ∀ s, FaceOn l s → s.card = k → φ s = signedCobd K ψ s := by
  classical
  induction l generalizing k φ with
  | nil => simp at hk
  | cons i l ih =>
    have hl' := (List.pairwise_cons.1 hl).2
    have hi : i ∉ l := fun h => lt_irrefl _ ((List.pairwise_cons.1 hl).1 _ h)
    obtain ⟨b⟩ := ‹Nonempty β›
    cases k with
    | zero =>
      refine ⟨0,fun s hs hc => ?_⟩
      have he := hclosed (insert (i,b) ∅) ((faceOn_empty l).insertVertex hi b) (by simp)
      have he' : φ ∅ = 0 := by simpa [signedCobd_singleton] using he
      rw [card_eq_zero.mp hc,he',map_zero,Pi.zero_apply]
    | succ k =>
      let A (a : β) := signedSlice i a φ
      let P := A b
      have hdiff (a : β) : ∀ s, FaceOn l s → s.card = k+1 → signedCobd K (P-A a) s = 0 := by
        intro s hs hc
        have hφa (v : β) := hclosed (insert (i,v) s) (hs.insertVertex hi v)
          (by rw [card_insert_color hi hs v,hc])
        have hz (v : β) := signedSlice_cobd hord hl v φ hs
        have hz' (v : β) : signedCobd K (A v) s = φ s := by
          have he := hz v
          change signedCobd K φ (insert (i,v) s) = φ s - signedCobd K (A v) s at he
          rw [hφa v] at he
          exact (sub_eq_zero.mp he.symm).symm
        rw [map_sub,Pi.sub_apply,hz' b,hz' a,sub_self]
      choose Q hQ using fun a => ih hl' k (by simpa using hk) (P-A a) (hdiff a)
      refine ⟨assembleSigned i P Q,fun s hs hc => ?_⟩
      rcases hs.cases with htail | ⟨a,t,ht,rfl⟩
      · rw [signedCobd_assemble_tail hi P Q htail]
        have hz := hclosed (insert (i,b) s) (htail.insertVertex hi b)
          (by rw [card_insert_color hi htail b,hc])
        have he := signedSlice_cobd hord hl b φ htail
        change signedCobd K φ (insert (i,b) s) = φ s - signedCobd K P s at he
        rw [hz] at he
        exact sub_eq_zero.mp he.symm
      · rw [card_insert_color hi ht a] at hc
        have htcard : t.card = k := by omega
        rw [signedCobd_assemble_insert hord hl P Q a ht, ← hQ a t ht htcard]
        change A a t = P t - (P t - A a t)
        ring

private def colorList (κ : Type*) [LinearOrder κ] [Fintype κ] : List κ :=
  (univ : Finset κ).sort (· ≤ ·)

omit [DecidableEq β] [LinearOrder (κ × β)] [Fintype β] [Nonempty β] in
private theorem colorList_sorted : (colorList κ).Pairwise (· < ·) :=
  List.sortedLT_iff_pairwise.1 (sortedLT_sort univ)

omit [DecidableEq β] [LinearOrder (κ × β)] [Fintype β] [Nonempty β] in
private theorem colorList_length : (colorList κ).length = Fintype.card κ := by
  simp [colorList]

omit [DecidableEq β] [LinearOrder (κ × β)] [Fintype β] [Nonempty β] in
private theorem faceOn_colorList (s : Finset (κ × β)) :
    FaceOn (colorList κ) s ↔ s ∈ multipartite κ β := by
  exact ⟨fun h => h.1,fun h => ⟨h,fun x _ => by simp [colorList]⟩⟩

omit [DecidableEq β] [LinearOrder (κ × β)] [Nonempty β] in
private theorem facesFin_colorList (k : ℕ) :
    SetChain.facesFin (multipartite κ β) k = facesOn β (colorList κ) k := by
  ext s
  rw [SetChain.mem_facesFin,mem_facesOn,faceOn_colorList]

omit [DecidableEq β] [LinearOrder (κ × β)] [Nonempty β] in
private theorem signedNorm_colorList (k : ℕ) (φ : Finset (κ × β) → K) :
    signedNorm (normalizedNorm (multipartite κ β)) (multipartite κ β) k φ =
      (signedSupportOn (colorList κ) k φ : ℝ) /
        ((Fintype.card κ).choose k * (Fintype.card β)^k : ℕ) := by
  rw [signedNorm_normalized,facesFin_colorList,signedSupportOn,
    card_facesOn (colorList_sorted (κ := κ)).nodup,colorList_length]

include hord in
omit [Fintype β] in
/-- Vanishing of signed cohomology below the top dimension of the complete
multipartite complex, with the color-order-compatible vertex order. -/
theorem signedCohomologyVanishes_multipartite {k : ℕ} (hk : k < Fintype.card κ) :
    SignedCohomologyVanishes K (multipartite κ β) k := by
  intro φ hφ
  obtain ⟨ψ,hψ⟩ := signedCohomologyVanishes_on hord (colorList_sorted (κ := κ)) k
    (by rwa [colorList_length]) φ fun s hs hc => hφ s ((faceOn_colorList s).1 hs) hc
  exact ⟨ψ, fun s hs hc => hψ s ((faceOn_colorList s).2 hs) hc⟩

include hord in
/-- Uniform arbitrary-field normalized cofilling on the complete multipartite complex.
The constant 4^r depends only on the number of colors r, not on the coefficient field
or the common size of the color classes. -/
theorem signedCofilling_multipartite {k : ℕ} (hk : k < Fintype.card κ) :
    SignedCofilling K (normalizedNorm (multipartite κ β)) (multipartite κ β) k
      ((4 : ℝ)^Fintype.card κ) := by
  intro φ
  let r := Fintype.card κ
  let n := Fintype.card β
  obtain ⟨ψ,hψ,hbound⟩ := exists_signed_primitive_on hord (colorList_sorted (κ := κ)) k
    (signedCobd K φ) ⟨φ,fun _ _ _ => rfl⟩
  refine ⟨ψ, fun s hs hc => (hψ s ((faceOn_colorList s).2 hs) hc).symm, ?_⟩
  rw [colorList_length] at hbound
  rw [signedNorm_colorList,signedNorm_colorList]
  let A := signedSupportOn (colorList κ) (k+1) (signedCobd K φ)
  let B := signedSupportOn (colorList κ) k ψ
  have h1 : (n : ℝ) * B ≤ (2 : ℝ)^r * A := by
    have hnat : n * B ≤ 2^r * A :=
      hbound.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    exact_mod_cast hnat
  have hn : 0 < (n : ℝ) := by exact_mod_cast Fintype.card_pos (α := β)
  have hc1 : (0 : ℝ) < r.choose k := by exact_mod_cast Nat.choose_pos hk.le
  have hc2 : (0 : ℝ) < r.choose (k+1) := by exact_mod_cast Nat.choose_pos hk
  have hc1' : (1 : ℝ) ≤ r.choose k := by exact_mod_cast Nat.choose_pos hk.le
  have hc2' : (r.choose (k+1) : ℝ) ≤ 2^r := by exact_mod_cast Nat.choose_le_two_pow r (k+1)
  change (B : ℝ) / ((r.choose k * n^k : ℕ) : ℝ) ≤
    (4 : ℝ)^r * ((A : ℝ) / ((r.choose (k+1) * n^(k+1) : ℕ) : ℝ))
  push_cast
  rw [pow_succ (n : ℝ)]
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity : 0 < (r.choose k : ℝ)*n^k)
    (by positivity : 0 < (r.choose (k+1) : ℝ)*(n^k*n))).2
  have hmul : (B : ℝ) * (r.choose (k+1) : ℝ) * n ≤ (4 : ℝ)^r * A * r.choose k := by
    calc
      _ = ((n : ℝ)*B) * r.choose (k+1) := by ring
      _ ≤ ((2 : ℝ)^r*A) * (2 : ℝ)^r := by gcongr
      _ = (4 : ℝ)^r*A := by rw [show (4 : ℝ) = 2*2 by norm_num,mul_pow]; ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hc1'
  calc
    _ = ((B : ℝ) * r.choose (k+1) * n) * n^k := by ring
    _ ≤ ((4 : ℝ)^r * A * r.choose k) * n^k := by gcongr
    _ = _ := by ring

end TopComb.TopologicalPach
