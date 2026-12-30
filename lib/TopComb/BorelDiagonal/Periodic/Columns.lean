module

public import TopComb.BorelDiagonal.Periodic.Fundamental

/-!
# Periodic diagonal classes from column exactness

A pivot contraction gives a homotopy for the horizontal differential
(`TopComb.BorelDiagonal.contract_homotopy`), so ordinary relative cocycles lift to column families
(`TopComb.BorelDiagonal.lift_to_columns`) and column exactness implies relative exactness in
positive degrees (`TopComb.BorelDiagonal.relative_exact_positive`). Hence a pure mod-two cycle of
dimension `d` with column exactness carries a periodic diagonal class with value `1` at every vertex
(`TopComb.BorelDiagonal.diagonal_of_columns`), and no almost-disjoint augmented chain map from the
full simplex with `d + 2` vertices is supported on it
(`TopComb.BorelDiagonal.no_full_simplex_of_columns`).
-/

@[expose] public section

noncomputable section
open Finset
open scoped BigOperators Classical
namespace TopComb.BorelDiagonal

variable {V : Type*} [DecidableEq V]

section HorizontalLift

variable [Fintype V]

/-- A chosen common vertex of two faces that meet. -/
noncomputable def pivot (s t : Finset V) (h : (s∩t).Nonempty) : V := Classical.choose h

omit [Fintype V] in
theorem pivot_mem (s t : Finset V) (h : (s∩t).Nonempty) : pivot s t h ∈ s∩t :=
  Classical.choose_spec h

/-- The pivot contraction of column families. -/
def contract (c : Columns V) : Columns V := fun S s t =>
  if h : (s∩t).Nonempty then
    if pivot s t h ∈ S then c (S.erase (pivot s t h)) s t else 0
  else 0

omit [Fintype V] in
theorem contract_support {c : Columns V} (hc : ColSupport c) : ColSupport (contract c) := by
  intro S s t h
  unfold contract
  split
  · rename_i he
    split
    · rename_i hp
      apply hc
      intro h'
      apply h
      have hmem := mem_inter.mp (pivot_mem s t he)
      exact ⟨by rw [← insert_erase hp]; exact insert_subset hmem.1 h'.1,
        by rw [← insert_erase hp]; exact insert_subset hmem.2 h'.2⟩
    · rfl
  · rfl

omit [Fintype V] in
theorem contract_relative (c : Columns V) (S : Finset V) : Relative (contract c S) := by
  intro s t h
  unfold contract
  have he : ¬ (s∩t).Nonempty := by
    rw [Finset.disjoint_iff_inter_eq_empty.mp h]
    simp
  simp [he]

omit [Fintype V] in
theorem vertical_support {c : Columns V} (hc : ColSupport c) : ColSupport (vertical c) := by
  intro S s t h
  unfold vertical delta
  rw [sum_eq_zero,sum_eq_zero,add_zero]
  · intro y hy
    exact hc S s (t.erase y) (fun h' => h ⟨h'.1,h'.2.trans (erase_subset _ _)⟩)
  · intro x hx
    exact hc S (s.erase x) t (fun h' => h ⟨h'.1.trans (erase_subset _ _),h'.2⟩)

theorem contract_homotopy (c : Columns V) (S s t : Finset V)
    (h : (s∩t).Nonempty) :
    horiz (contract c) S s t + contract (horiz c) S s t = c S s t := by
  classical
  let a := pivot s t h
  by_cases ha : a ∈ S
  · have hset : univ \ S.erase a = insert a (univ \ S) := by
      ext b
      by_cases hb : b=a
      · subst b; simp
      · simp [hb]
    have h1 : horiz (contract c) S s t =
        ∑ b ∈ univ \ S, c (insert b (S.erase a)) s t := by
      unfold horiz contract
      apply sum_congr rfl
      intro b hb
      have hb' := (mem_sdiff.mp hb).2
      have hba : b ≠ a := fun he=>hb' (he.symm ▸ ha)
      simp only [dite_eq_left h]
      change (if a ∈ insert b S then c ((insert b S).erase a) s t else 0) = _
      rw [ite_eq_left (mem_insert_of_mem ha),erase_insert_of_ne hba]
    have h2 : contract (horiz c) S s t =
        ∑ b ∈ univ \ S.erase a, c (insert b (S.erase a)) s t := by
      simp [contract,h,a,ha,horiz]
    rw [h1,h2,hset,sum_insert (by simp [ha]),insert_erase ha,← add_assoc]
    rw [add_comm (∑ b ∈ univ \ S, c (insert b (S.erase a)) s t) (c S s t),
        add_assoc,sum_self_zmod2,add_zero]
  · have he : a ∈ univ \ S := by simp [ha]
    have h1 : horiz (contract c) S s t=c S s t := by
      unfold horiz
      rw [sum_eq_single a]
      · simp [contract,h,a,erase_insert ha]
      · intro b hb hba
        have h' : a ∉ insert b S := by simp [Ne.symm hba,ha]
        simp [contract,h,show pivot s t h ∉ insert b S from h']
      · intro hne
        exact (hne he).elim
    rw [h1]
    simp [contract,h,show pivot s t h ∉ S from ha]

/-- The column family with the given cochain in the column of the empty set. -/
def initialLayer (f : Cochain V) : Columns V := fun S => if S=∅ then f else 0

/-- The successive layers of the lift of a cochain to column families. -/
def layers (f : Cochain V) : ℕ → Columns V
  | 0 => contract (initialLayer f)
  | k+1 => contract (vertical (layers f k))

omit [Fintype V] in
theorem initialLayer_support (f : Cochain V) : ColSupport (initialLayer f) := by
  intro S s t h
  unfold initialLayer
  split
  · rename_i he
    subst S
    simp at h
  · rfl

omit [Fintype V] in
theorem layers_support (f : Cochain V) (n : ℕ) : ColSupport (layers f n) := by
  induction n with
  | zero => exact contract_support (initialLayer_support f)
  | succ n ih => exact contract_support (vertical_support ih)

omit [Fintype V] in
theorem layers_relative (f : Cochain V) (n : ℕ) (S : Finset V) :
    Relative (layers f n S) := by
  cases n <;> apply contract_relative

theorem initial_horiz_zero (f : Cochain V) : horiz (initialLayer f) = 0 := by
  funext S s t
  simp [horiz,initialLayer]

theorem layer_zero_horiz (T : Set (Finset V)) (f : Cochain V)
    (hf : ∀ s ∈ T, ∀ t ∈ T, Disjoint s t → f s t=0) :
    ∀ S, EqOnFaces T (horiz (layers f 0) S) (initialLayer f S) := by
  intro S s hs t ht
  by_cases h : (s∩t).Nonempty
  · have he := contract_homotopy (initialLayer f) S s t h
    rw [initial_horiz_zero] at he
    simpa [layers,contract] using he
  · have hd : Disjoint s t := Finset.disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp
        h)
    have hleft : horiz (layers f 0) S s t=0 := by
      apply sum_eq_zero
      intro a ha
      exact layers_relative f 0 _ _ _ hd
    rw [hleft]
    unfold initialLayer
    split
    · exact (hf s hs t ht hd).symm
    · rfl

theorem layers_horiz {q : ℕ} (T : Set (Finset V)) (hT : ClosedFaces T) (f : Cochain V)
    (hf : Good T q f) (hfδ : EqOnFaces T (delta f) 0) (n : ℕ) :
    ∀ S, EqOnFaces T (horiz (layers f (n+1)) S) (vertical (layers f n) S) := by
  induction n with
  | zero =>
    have h0 := layer_zero_horiz T f hf.1
    have hδ : ∀ S, EqOnFaces T (horiz (vertical (layers f 0)) S) 0 := by
      intro S
      rw [horiz_vert]
      have he := delta_eqOnFaces hT (h0 S)
      change EqOnFaces T (delta (horiz (layers f 0) S)) _ at he
      have h' : EqOnFaces T (delta (initialLayer f S)) 0 := by
        by_cases hS : S=∅
        · subst S
          simpa [initialLayer] using hfδ
        · simpa [initialLayer,hS,delta_zero] using (show EqOnFaces T 0 0 from fun _ _ _ _=>rfl)
      exact fun s hs t ht => (he s hs t ht).trans (h' s hs t ht)
    intro S s hs t ht
    by_cases h : (s∩t).Nonempty
    · have he := contract_homotopy (vertical (layers f 0)) S s t h
      have hz : contract (horiz (vertical (layers f 0))) S s t=0 := by
        simp [contract,h,hδ _ s hs t ht]
      rw [hz,add_zero] at he
      exact he
    · have hd : Disjoint s t := Finset.disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp
          h)
      have hleft : horiz (layers f 1) S s t=0 := by
        apply sum_eq_zero
        intro a ha
        exact layers_relative f 1 _ _ _ hd
      rw [hleft]
      unfold vertical delta
      have h1 : (∑ x ∈ s, layers f 0 S (s.erase x) t)=0 :=
        sum_eq_zero (fun x hx=>layers_relative f 0 S _ _ (hd.mono_left (erase_subset _ _)))
      have h2 : (∑ y ∈ t, layers f 0 S s (t.erase y))=0 :=
        sum_eq_zero (fun y hy=>layers_relative f 0 S _ _ (hd.mono_right (erase_subset _ _)))
      rw [h1,h2,add_zero]
  | succ n ih =>
    have hδ : ∀ S, EqOnFaces T (horiz (vertical (layers f (n+1))) S) 0 := by
      intro S
      rw [horiz_vert]
      have h := delta_eqOnFaces hT (ih S)
      change EqOnFaces T (delta (horiz (layers f (n+1)) S)) (delta (delta (layers f n S))) at h
      rw [delta_delta] at h
      exact h
    intro S s hs t ht
    by_cases h : (s∩t).Nonempty
    · have he := contract_homotopy (vertical (layers f (n+1))) S s t h
      have hz : contract (horiz (vertical (layers f (n+1)))) S s t=0 := by
        simp [contract,h,hδ _ s hs t ht]
      rw [hz,add_zero] at he
      exact he
    · have hd : Disjoint s t := Finset.disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp
          h)
      have hleft : horiz (layers f (n+1+1)) S s t=0 := by
        apply sum_eq_zero
        intro a ha
        exact layers_relative f _ _ _ _ hd
      rw [hleft]
      unfold vertical delta
      have h1 : (∑ x ∈ s, layers f (n+1) S (s.erase x) t)=0 :=
        sum_eq_zero (fun x hx=>layers_relative f _ S _ _ (hd.mono_left (erase_subset _ _)))
      have h2 : (∑ y ∈ t, layers f (n+1) S s (t.erase y))=0 :=
        sum_eq_zero (fun y hy=>layers_relative f _ S _ _ (hd.mono_right (erase_subset _ _)))
      rw [h1,h2,add_zero]

omit [Fintype V] in
theorem layers_degree {q : ℕ} (T : Set (Finset V)) (hT : ClosedFaces T) (f : Cochain V)
    (hf : Good T q f) (n : ℕ) :
    ∀ S, Good T (q+n) (layers f n S) := by
  induction n with
  | zero =>
    intro S
    constructor
    · intro s hs t ht hdis
      exact layers_relative f 0 S s t hdis
    · intro s hs t ht hq
      have hq' : s.card+t.card≠q+2 := by omega
      unfold layers contract
      split
      · split
        · unfold initialLayer
          split
          · exact hf.2 s hs t ht hq'
          · rfl
        · rfl
      · rfl
  | succ n ih =>
    intro S
    constructor
    · intro s hs t ht hdis
      exact layers_relative f _ S s t hdis
    · intro s hs t ht hq
      have hq' : s.card+t.card≠q+n+1+2 := by omega
      simp [layers,contract,vertical,(good_delta hT (ih _)).2 s hs t ht hq']

/-- Ordinary cocycles lift through the horizontal augmented simplex
resolution, including all boundary supports. -/
theorem lift_to_columns (T : Set (Finset V)) (hT : ClosedFaces T) (q : ℕ) (hq : 0<q)
    (f : Cochain V) (hf : Good T q f) (hδ : EqOnFaces T (delta f) 0) :
    ∃ c, Inhomogeneous T (q-1) c ∧ EqOnFaces T (horiz c ∅) f := by
  let c : Columns V := fun S => layers f (S.card-1) S
  have hhor (S : Finset V) : horiz c S = horiz (layers f S.card) S := by
    funext s t
    unfold horiz
    apply sum_congr rfl
    intro a ha
    simp [c,card_insert_of_notMem (mem_sdiff.mp ha).2]
  refine ⟨c,⟨?_,?_,?_⟩,?_⟩
  · intro S
    exact layers_support f _ S
  · intro S hS
    have h := (layers_degree T hT f hf (S.card-1) S).2
    have h' : q + (S.card-1) = q-1+S.card := by have := card_pos.mpr hS; omega
    rwa [h'] at h
  · intro S hS
    rw [hhor S]
    have h := layers_horiz T hT f hf hδ (S.card-1) S
    have hc' : S.card-1+1=S.card := by have := card_pos.mpr hS; omega
    rw [hc'] at h
    exact fun s hs t ht => (h s hs t ht).symm
  · rw [hhor ∅]
    have h := layer_zero_horiz T f hf.1 ∅
    simpa [initialLayer] using h

/-- Local product exactness forces ordinary relative exactness in every
positive cochain degree below d. -/
theorem relative_exact_positive (T : Set (Finset V)) (hT : ClosedFaces T)
    (d : ℕ) (hb : FaceBound T d) (hex : ColumnExact T d)
    (q : ℕ) (hq : 0<q) (hqd : q<d) (f : Cochain V)
    (hf : Good T q f) (hδ : EqOnFaces T (delta f) 0) :
    ∃ g, Good T (q-1) g ∧ EqOnFaces T (delta g) f := by
  obtain ⟨c,hc,hf'⟩ := lift_to_columns T hT q hq f hf hδ
  have hz : DescentAbove T (q-1) (d+1) 0 c := by
    refine ⟨?_,?_,?_⟩
    · intro S s t h
      rfl
    · intro S hS s hs t ht hq'
      rfl
    · intro S hS s hs t ht
      have hnot : ¬(S⊆s ∧ S⊆t) := by
        intro he
        have hsc := card_le_card he.1
        have hsb := hb s hs
        omega
      have hzero := hc.1 S s t hnot
      simp [delta,horiz,hzero]
  obtain ⟨w,hw,_⟩ := descent_below T d (q-1) (d+1) 0 c hex hz hc (by omega)
  refine ⟨horiz w ∅,augment_good T (q-1) w hw.1 hw.2.1,?_⟩
  have h := augment_descent T (q-1) w c hw
  exact fun s hs t ht => (h s hs t ht).trans (hf' s hs t ht)

/-- Complete target cocycle data from the finite mod-two local homology
conditions (the local Künneth lemma remains the separate input). -/
theorem diagonal_of_columns (T : Set (Finset V)) (d : ℕ) (hd : 0<d)
    (hT : ClosedFaces T) (hb : FaceBound T d) (hpure : PureVertices T d)
    (hEven : EvenRidges T d) (hex : ColumnExact T d) :
    ∃ u, DiagonalData T u d := by
  obtain ⟨u0,u1,h0,h0δ,h1,h1δ,htr⟩ := ordinary_diagonal T d hd hT hb hEven hex
  have he : ExactBelow T d := by
    intro q hq f hf hδ
    split
    · rename_i hq0
      -- Degree-zero cocycles are constant on each incident-vertex
      -- component; the relative condition forces the diagonal value zero
      -- because a facet has two distinct vertices.
      intro s hs t ht
      by_cases hd' : Disjoint s t
      · exact hf.1 _ hs _ ht hd'
      · by_cases hcard : s.card+t.card=q+2
        · have hne : (s∩t).Nonempty := by
            rw [← not_disjoint_iff_nonempty_inter]
            exact hd'
          obtain ⟨v,hv⟩ := hne
          have hv' := mem_inter.mp hv
          have hsc : s.card=1 := by
            have h1 := card_pos.mpr ⟨v,hv'.1⟩
            have h2 := card_pos.mpr ⟨v,hv'.2⟩
            omega
          have htc : t.card=1 := by omega
          have hs' : s={v} := (eq_of_subset_of_card_le (by simpa using hv'.1 : {v}⊆s)
            (by rw [hsc,card_singleton])).symm
          have ht' : t={v} := (eq_of_subset_of_card_le (by simpa using hv'.2 : {v}⊆t)
            (by rw [htc,card_singleton])).symm
          subst s
          subst t
          obtain ⟨τ,hτ,hvτ,hτc⟩ := hpure v hs
          have hpos : (τ.erase v).Nonempty := by
            apply card_pos.mp
            rw [card_erase_of_mem hvτ,hτc]
            omega
          obtain ⟨w,hw⟩ := hpos
          have hwv := (mem_erase.mp hw).1
          have hwτ := (mem_erase.mp hw).2
          have he : ({w,v} : Finset V) ∈ T :=
            hT τ hτ _ (insert_subset hwτ (singleton_subset_iff.mpr hvτ))
          have hws : ({w} : Finset V) ∈ T := hT τ hτ _ (singleton_subset_iff.mpr hwτ)
          have hemp : (∅ : Finset V) ∈ T := hT τ hτ _ (empty_subset _)
          have h' := hδ {w,v} he {v} ht
          have hdis : Disjoint ({w} : Finset V) {v} := by simp [hwv]
          unfold delta at h'
          rw [sum_insert (by simpa using hwv),sum_singleton,sum_singleton,
            erase_insert (by simpa using hwv)] at h'
          simp [erase_insert_of_ne hwv,hf.1 _ hws _ ht hdis,hf.1 _ he _ hemp (by simp)] at h'
          exact h'
        · exact hf.2 _ hs _ ht hcard
    · rename_i hne
      exact relative_exact_positive T hT d hb hex q (by omega) hq f hf hδ
  obtain ⟨u,hu0,hu⟩ := extend_periodic_lift T d hd he u0 u1 h0 h0δ h1 h1δ
  refine ⟨u,lift_of_localTrace T d hT u hu ?_⟩
  intro v hv
  obtain ⟨τ,hτ,hvτ,hc⟩ := hpure v hv
  exact ⟨τ.erase v,notMem_erase _ _,by rwa [insert_erase hvτ],
    by rw [card_erase_of_mem hvτ,hc]; omega,by rw [hu0]; exact htr τ hτ hc v hvτ⟩

end HorizontalLift

section Endpoint

variable {W : Type*} [DecidableEq W] [Fintype W]

/-- Forbidden full simplex for a finite triangulated target carrying the
stated local product exactness. The only remaining manifold-specific
input is ColumnExact; all global descent and equivariant obstruction
are actual finite cochain constructions. -/
theorem no_full_simplex_of_columns {a : Chains V →ₗ[F] Chains W}
    {T : Set (Finset W)} {d : ℕ} (hd : 0<d)
    (hT : ClosedFaces T) (hb : FaceBound T d) (hpure : PureVertices T d)
    (hEven : EvenRidges T d) (hex : ColumnExact T d)
    (ha : IsChainMap a) (hs : SupportedMap a T) (hdis : AlmostDisjoint a)
    (haug : AugmentedVertices a) (v a₀ : V) (B : Finset V)
    (hv : v ∉ B) (ha₀ : a₀ ∉ B) (hva : v ≠ a₀) (hcard : B.card=d) : False := by
  obtain ⟨u,hu⟩ := diagonal_of_columns T d hd hT hb hpure hEven hex
  exact no_full_simplex_of_diagonalData ha hs hdis haug hu v a₀ B hv ha₀ hva hcard

end Endpoint

end TopComb.BorelDiagonal
