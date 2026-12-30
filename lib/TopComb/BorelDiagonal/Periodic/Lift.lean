module

public import TopComb.BorelDiagonal.Periodic.Cochains

/-!
# Lifting periodic cochains from exactness

Let `T` be a family of faces closed under subsets. If the relative product complex of `T` is exact
below degree `d` (`ExactBelow`), then a cocycle of degree `d` and a symmetric primitive of it extend
to a full periodic sequence of length `d` (`TopComb.BorelDiagonal.extend_periodic_lift`). The common
trace of a cochain over a face `S` sums the values on the pairs `(S ∪ L, S ∪ (B \ L))`; it satisfies
a coboundary formula (`TopComb.BorelDiagonal.commonTrace_delta`), and the value of a periodic lift
at a vertex pair is the local trace through a facet containing the vertex
(`TopComb.BorelDiagonal.splitEval_partialLift`, `TopComb.BorelDiagonal.lift_of_localTrace`).
-/

@[expose] public section

noncomputable section
open Finset
open scoped BigOperators Classical
namespace TopComb.BorelDiagonal

variable {V : Type*} [DecidableEq V]

section RelativeLift

variable {V : Type*} [DecidableEq V]

/-- A family of finite sets closed under taking subsets. -/
def ClosedFaces (T : Set (Finset V)) : Prop :=
  ∀ s ∈ T, ∀ t ⊆ s, t ∈ T

/-- Two cochains agree on all pairs of faces of `T`. -/
def EqOnFaces (T : Set (Finset V)) (f g : Cochain V) : Prop :=
  ∀ s ∈ T, ∀ t ∈ T, f s t = g s t

/-- A cochain is homogeneous of degree `q` on `T`: it vanishes on pairs of faces of `T` of total
size other than `q + 2`. -/
def DegreeOn (T : Set (Finset V)) (q : ℕ) (f : Cochain V) : Prop :=
  ∀ s ∈ T, ∀ t ∈ T, s.card+t.card≠q+2 → f s t = 0

/-- A relative cochain on `T` that is homogeneous of degree `q`. -/
def Good (T : Set (Finset V)) (q : ℕ) (f : Cochain V) : Prop :=
  RelativeOn T f ∧ DegreeOn T q f

theorem delta_eqOnFaces {T : Set (Finset V)} (hT : ClosedFaces T)
    {f g : Cochain V} (h : EqOnFaces T f g) :
    EqOnFaces T (delta f) (delta g) := by
  intro s hs t ht
  unfold delta
  congr 1
  · apply sum_congr rfl
    intro x hx
    exact h _ (hT _ hs _ (erase_subset _ _)) _ ht
  · apply sum_congr rfl
    intro x hx
    exact h _ hs _ (hT _ ht _ (erase_subset _ _))

omit [DecidableEq V] in
theorem norm_eqOnFaces {T : Set (Finset V)} {f g : Cochain V} (h : EqOnFaces T f g) :
    EqOnFaces T (norm f) (norm g) := by
  intro s hs t ht
  simp [norm,h s hs t ht,h t ht s hs]

theorem delta_norm (f : Cochain V) : delta (norm f) = norm (delta f) := by
  funext s t
  simp only [delta,norm,Finset.sum_add_distrib]
  abel

omit [DecidableEq V] in
theorem norm_norm (f : Cochain V) : norm (norm f) = 0 := by
  funext s t
  simp only [norm,Pi.zero_apply]
  rw [add_comm (f t s) (f s t),sum_self_zmod2]

theorem delta_zero : delta (0 : Cochain V) = 0 := by
  funext s t
  simp [delta]

omit [DecidableEq V] in
theorem norm_zero : norm (0 : Cochain V) = 0 := by
  funext s t
  simp [norm]

theorem doubleErase_sum_zero (s : Finset V) (f : Finset V → F) :
    (∑ x ∈ s, ∑ y ∈ s.erase x, f ((s.erase x).erase y))=0 := by
  classical
  let S := s.sigma (fun x=>s.erase x)
  have hs : (∑ x ∈ s, ∑ y ∈ s.erase x, f ((s.erase x).erase y)) =
    ∑ p ∈ S, f ((s.erase p.1).erase p.2) := by
    unfold S
    rw [Finset.sum_sigma]
  rw [hs]
  apply Finset.sum_involution (M:=F) (ι:=Sigma fun _ : V => V) (s:=S)
    (f:=fun p => f ((s.erase p.1).erase p.2))
    (fun p _ => (⟨p.2,p.1⟩ : Sigma fun _ : V => V))
  · intro p hp
    have he : (s.erase p.1).erase p.2 = (s.erase p.2).erase p.1 := by
      ext x
      simp only [mem_erase]
      tauto
    rw [he]
    exact sum_self_zmod2 _
  · intro p hp _
    exact fun he => (mem_erase.mp (mem_sigma.mp hp).2).1 (congrArg Sigma.fst he)
  · intro p hp
    obtain ⟨hp1,hp2⟩ := mem_sigma.mp hp
    exact mem_sigma.mpr ⟨(mem_erase.mp hp2).2,mem_erase.mpr ⟨(mem_erase.mp hp2).1.symm,hp1⟩⟩
  · intro p hp
    cases p
    rfl

theorem delta_delta (f : Cochain V) : delta (delta f)=0 := by
  funext s t
  simp only [delta,Finset.sum_add_distrib]
  rw [doubleErase_sum_zero s (fun u => f u t),doubleErase_sum_zero t (fun u => f s u)]
  rw [Finset.sum_comm (s:=t) (t:=s)]
  simp [sum_self_zmod2]

omit [DecidableEq V] in
theorem good_norm {T : Set (Finset V)} {q : ℕ} {f : Cochain V} (h : Good T q f) :
    Good T q (norm f) := by
  constructor
  · intro s hs t ht hst
    simp [norm,h.1 s hs t ht hst,h.1 t ht s hs hst.symm]
  · intro s hs t ht hst
    simp [norm,h.2 s hs t ht hst,h.2 t ht s hs (by omega)]

theorem good_delta {T : Set (Finset V)} (hT : ClosedFaces T) {q : ℕ} {f : Cochain V}
    (h : Good T q f) : Good T (q+1) (delta f) := by
  constructor
  · intro s hs t ht hst
    unfold delta
    rw [Finset.sum_eq_zero,Finset.sum_eq_zero,add_zero]
    · intro y hy
      exact h.1 _ hs _ (hT _ ht _ (erase_subset _ _)) (hst.mono_right (erase_subset _ _))
    · intro x hx
      exact h.1 _ (hT _ hs _ (erase_subset _ _)) _ ht (hst.mono_left (erase_subset _ _))
  · intro s hs t ht hst
    unfold delta
    rw [Finset.sum_eq_zero,Finset.sum_eq_zero,add_zero]
    · intro y hy
      apply h.2 _ hs _ (hT _ ht _ (erase_subset _ _))
      rw [card_erase_of_mem hy]
      have := card_pos.mpr ⟨y,hy⟩
      omega
    · intro x hx
      apply h.2 _ (hT _ hs _ (erase_subset _ _)) _ ht
      rw [card_erase_of_mem hx]
      have := card_pos.mpr ⟨x,hx⟩
      omega

/-- Ordinary relative cohomology vanishes below the target dimension. The
explicit cochain formulation is equivalent to exactness of the relative
ordinary complex, and keeps all support and degree conditions visible. -/
def ExactBelow (T : Set (Finset V)) (d : ℕ) : Prop :=
  ∀ q < d, ∀ f : Cochain V, Good T q f → EqOnFaces T (delta f) 0 →
    if q = 0 then EqOnFaces T f 0
    else ∃ g, Good T (q-1) g ∧ EqOnFaces T (delta g) f

/-- A graded periodic sequence on `T` up to index `n`: the `i`-th cochain is relative of degree `d -
i`, the first is a cocycle and the coboundary of each further one is the symmetrization of the
previous one. -/
def PartialLift (T : Set (Finset V)) (d n : ℕ) (u : ℕ → Cochain V) : Prop :=
  (∀ i ≤ n, Good T (d-i) (u i)) ∧ EqOnFaces T (delta (u 0)) 0 ∧
  ∀ i < n, EqOnFaces T (delta (u (i+1))) (norm (u i))

/-- Solve the remaining periodic cocycle equations from exactness below d,
once the ordinary diagonal cocycle and its first symmetric primitive are
given. All choices are actual cochains. -/
theorem extend_periodic_lift (T : Set (Finset V)) (d : ℕ) (hd : 1≤d)
    (hex : ExactBelow T d)
    (u0 u1 : Cochain V) (hu0 : Good T d u0) (h0 : EqOnFaces T (delta u0) 0)
    (hu1 : Good T (d-1) u1) (h1 : EqOnFaces T (delta u1) (norm u0)) :
    ∃ u : ℕ → Cochain V, u 0=u0 ∧ PartialLift T d d u := by
  have hexist : ∀ n, 1≤n → n≤d → ∃ u, u 0=u0 ∧ PartialLift T d n u := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      intro hn hn'
      by_cases hz : n=0
      · subst n
        let u : ℕ → Cochain V := fun j => if j=0 then u0 else u1
        refine ⟨u,by simp [u],?_,?_,?_⟩
        · intro i hi
          rcases (show i=0 ∨ i=1 by omega) with rfl | rfl
          · simpa [u] using hu0
          · simpa [u] using hu1
        · simpa [u] using h0
        · intro i hi
          have : i=0 := by omega
          subst i
          simpa [u] using h1
      · obtain ⟨u,hEq,hU⟩ := ih (by omega) (by omega)
        have hclosed : EqOnFaces T (delta (norm (u n))) 0 := by
          rw [delta_norm]
          have h' : EqOnFaces T (delta (u n)) (norm (u (n-1))) := by
            have he := hU.2.2 (n-1) (by omega)
            rwa [show n-1+1=n by omega] at he
          have hnrm := norm_eqOnFaces h'
          rwa [norm_norm] at hnrm
        have ht : 0<d-n := by omega
        have hg := hex (d-n) (by omega) (norm (u n)) (good_norm (hU.1 n le_rfl)) hclosed
        rw [ite_eq_right (by omega)] at hg
        obtain ⟨w,hw,hw'⟩ := hg
        let u' : ℕ → Cochain V := fun j => if j=n+1 then w else u j
        refine ⟨u',by simp [u',hEq],?_,?_,?_⟩
        · intro i hi
          by_cases he : i=n+1
          · subst i
            simpa [u',show d-(n+1)=d-n-1 by omega] using hw
          · have hi' : i≤n := by omega
            simp [u',he,hU.1 i hi']
        · simpa [u'] using hU.2.1
        · intro i hi
          by_cases he : i=n
          · subst i
            simpa [u'] using hw'
          · have hi' : i<n := by omega
            have hi₀ : i≠n+1 := by omega
            have hi₁ : i+1≠n+1 := by omega
            simpa [u',hi₀,hi₁,he] using hU.2.2 i hi'
  exact hexist d hd le_rfl

end RelativeLift

section Trace

/-- A cochain supported on the pairs of faces that both contain `S`. -/
def CommonSupport (S : Finset V) (f : Cochain V) : Prop :=
  ∀ s t, ¬ (S ⊆ s ∧ S ⊆ t) → f s t = 0

/-- The common trace of a cochain over `S`: the sum of its values on the pairs `(S ∪ L, S ∪ (B \
L))` for `L ⊆ B`. -/
def commonTrace (f : Cochain V) (S B : Finset V) : F :=
  ∑ L ∈ B.powerset, f (S ∪ L) (S ∪ (B \ L))

theorem commonTrace_singleton (f : Cochain V) (v : V) (B : Finset V) :
    commonTrace f {v} B = splitEval f v B := by
  simp [commonTrace,splitEval]

theorem commonTrace_empty (f : Cochain V) (S : Finset V) :
    commonTrace f S ∅ = f S S := by
  simp [commonTrace]

/-- Removing a distinguished common label from either side gives precisely
the two halves of the preceding trace. -/
theorem commonTrace_split (f : Cochain V) (S B : Finset V) (a : V) (ha : a ∉ B) :
    commonTrace f S (insert a B) =
      ∑ L ∈ B.powerset,
        (f (S ∪ insert a L) (S ∪ (B \ L)) +
         f (S ∪ L) (S ∪ insert a (B \ L))) := by
  classical
  unfold commonTrace
  rw [powerset_insert,sum_union]
  · rw [sum_image,sum_add_distrib]
    · have h1 : (∑ L ∈ B.powerset, f (S ∪ L) (S ∪ (insert a B \ L))) =
          ∑ L ∈ B.powerset, f (S ∪ L) (S ∪ insert a (B \ L)) := by
        apply sum_congr rfl
        intro L hL
        congr 2
        ext x
        by_cases h : x=a
        · subst x; simp [show a ∉ L from fun ha' => ha (mem_powerset.mp hL ha')]
        · simp [h]
      have h2 : (∑ L ∈ B.powerset,
          f (S ∪ insert a L) (S ∪ (insert a B \ insert a L))) =
          ∑ L ∈ B.powerset, f (S ∪ insert a L) (S ∪ (B \ L)) := by
        apply sum_congr rfl
        intro L hL
        rw [insert_sdiff_insert,sdiff_insert_of_notMem ha]
      rw [h1,h2,add_comm]
    · intro L hL M hM h
      have hl := fun h' : a ∈ L => ha (mem_powerset.mp hL h')
      have hm := fun h' : a ∈ M => ha (mem_powerset.mp hM h')
      simpa [erase_insert hl,erase_insert hm] using congrArg (fun U => U.erase a) h
  · apply Finset.disjoint_left.mpr
    intro L hL hR
    obtain ⟨M,hM,rfl⟩ := mem_image.mp hR
    exact ha (mem_powerset.mp hL (mem_insert_self _ _))

theorem commonTrace_delta (f : Cochain V) (S B : Finset V) (a : V)
    (hf : CommonSupport S f) (hSB : Disjoint S B)
    (haS : a ∉ S) (haB : a ∉ B) :
    commonTrace (delta f) (insert a S) B = commonTrace f S (insert a B) := by
  classical
  rw [commonTrace_split f S B a haB]
  unfold commonTrace
  have hterm (L : Finset V) (hL : L ∈ B.powerset) :
      delta f (insert a S ∪ L) (insert a S ∪ (B \ L)) =
        (f (S ∪ L) (S ∪ insert a (B \ L)) +
         f (S ∪ insert a L) (S ∪ (B \ L))) +
        (∑ x ∈ L, f (insert a S ∪ (L.erase x)) (insert a S ∪ (B \ L))) +
        ∑ y ∈ B \ L, f (insert a S ∪ L) (insert a S ∪ ((B \ L).erase y)) := by
    have hl := mem_powerset.mp hL
    have hSL : Disjoint S L := hSB.mono_right hl
    have hSR : Disjoint S (B \ L) := hSB.mono_right sdiff_subset
    have haL : a ∉ L := fun h => haB (hl h)
    have haR : a ∉ B \ L := fun h => haB (mem_sdiff.mp h).1
    have hASL : Disjoint (insert a S) L := by simp [disjoint_insert_left,haL,hSL]
    have hASR : Disjoint (insert a S) (B \ L) := by simp [disjoint_insert_left,haR,hSR]
    unfold delta
    rw [sum_union hASL,sum_union hASR,sum_insert haS,sum_insert haS]
    have hstart₁ : (insert a S ∪ L).erase a = S ∪ L := by
      ext x
      by_cases hx : x=a
      · subst x; simp [haS,haL]
      · simp [hx]
    have hstart₂ : (insert a S ∪ (B \ L)).erase a = S ∪ (B \ L) := by
      ext x
      by_cases hx : x=a
      · subst x; simp [haS,haR]
      · simp [hx]
    rw [hstart₁,hstart₂]
    have hz₁ : (∑ x ∈ S, f ((insert a S ∪ L).erase x) (insert a S ∪ (B \ L))) = 0 := by
      apply sum_eq_zero
      intro x hx
      exact hf _ _ (fun h=>notMem_erase x _ (h.1 hx))
    have hz₂ : (∑ y ∈ S, f (insert a S ∪ L) ((insert a S ∪ (B \ L)).erase y)) = 0 := by
      apply sum_eq_zero
      intro x hx
      exact hf _ _ (fun h=>notMem_erase x _ (h.2 hx))
    have hdel₁ : (∑ x ∈ L, f ((insert a S ∪ L).erase x) (insert a S ∪ (B \ L))) =
        ∑ x ∈ L, f (insert a S ∪ (L.erase x)) (insert a S ∪ (B \ L)) := by
      apply sum_congr rfl
      intro x hx
      congr 2
      ext y
      by_cases he : y=x
      · subst y; have hh := Finset.disjoint_left.mp hASL.symm hx
        simpa using hh
      · simp [he]
    have hdel₂ : (∑ y ∈ B \ L, f (insert a S ∪ L) ((insert a S ∪ (B \ L)).erase y)) =
        ∑ y ∈ B \ L, f (insert a S ∪ L) (insert a S ∪ ((B \ L).erase y)) := by
      apply sum_congr rfl
      intro y hy
      congr 2
      ext x
      by_cases he : x=y
      · subst x; have hh := Finset.disjoint_left.mp hASR.symm hy
        simpa using hh
      · simp [he]
    rw [hz₁,hz₂,hdel₁,hdel₂]
    simp only [add_zero]
    rw [show insert a S ∪ L = S ∪ insert a L by ext x; simp,
        show insert a S ∪ (B \ L) = S ∪ insert a (B \ L) by ext x; simp]
    abel
  rw [sum_congr rfl hterm]
  have hc : (∑ L ∈ B.powerset, ∑ x ∈ L,
      f (insert a S ∪ (L.erase x)) (insert a S ∪ (B \ L))) =
      ∑ L ∈ B.powerset, ∑ y ∈ B \ L,
      f (insert a S ∪ L) (insert a S ∪ ((B \ L).erase y)) := by
    simpa [union_insert,insert_union] using
      (erase_partition_left (fun s t => insert a S ∪ s |> fun u => f u (insert a S ∪ t))
         a a B)
  rw [sum_add_distrib,sum_add_distrib,hc,add_assoc,sum_self_zmod2,add_zero]
  apply sum_congr rfl
  intro L _
  exact add_comm _ _

end Trace

section LocalEval

/-- The restriction of a cochain to the pairs of subsets of a facet `τ`. -/
def restrictFacet (f : Cochain V) (τ : Finset V) : Cochain V :=
  fun s t => if s ⊆ τ ∧ t ⊆ τ then f s t else 0

theorem restrictFacet_relative {q : ℕ} {T : Set (Finset V)} {τ : Finset V}
    (hT : ClosedFaces T) (ht : τ ∈ T) {f : Cochain V} (hf : Good T q f) :
    Relative (restrictFacet f τ) := by
  intro s t hdis
  unfold restrictFacet
  split
  · rename_i h
    exact hf.1 s (hT τ ht s h.1) t (hT τ ht t h.2) hdis
  · rfl

theorem restrictFacet_delta {f : Cochain V} {τ s t : Finset V}
    (hs : s ⊆ τ) (ht : t ⊆ τ) :
    delta (restrictFacet f τ) s t = delta f s t := by
  unfold delta restrictFacet
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro x hx
    simp [ht,(erase_subset x s).trans hs]
  · apply sum_congr rfl
    intro y hy
    simp [hs,(erase_subset y t).trans ht]

theorem halfEval_congr {τ : Finset V} {f g : Cochain V} {v a : V} {B : Finset V}
    (h : ∀ s ⊆ τ, ∀ t ⊆ τ, f s t=g s t)
    (hsub : insert v (insert a B) ⊆ τ) :
    halfEval f v a B=halfEval g v a B := by
  unfold halfEval
  apply sum_congr rfl
  intro L hL
  apply h
  · exact (insert_subset_insert v (insert_subset_insert a (mem_powerset.mp hL))).trans hsub
  · exact (insert_subset_insert v (sdiff_subset.trans (subset_insert a B))).trans hsub

theorem splitEval_congr {τ : Finset V} {f g : Cochain V} {v : V} {B : Finset V}
    (h : ∀ s ⊆ τ, ∀ t ⊆ τ, f s t=g s t)
    (hsub : insert v B ⊆ τ) :
    splitEval f v B=splitEval g v B := by
  unfold splitEval
  apply sum_congr rfl
  intro L hL
  exact h _ ((insert_subset_insert v (mem_powerset.mp hL)).trans hsub)
    _ ((insert_subset_insert v sdiff_subset).trans hsub)

/-- Periodic lifting evaluates at each vertex by the ordinary local trace
of a facet through it. Only actual target faces are needed. -/
theorem splitEval_partialLift (T : Set (Finset V)) {τ : Finset V}
    (hT : ClosedFaces T) (ht : τ ∈ T) (d : ℕ) (u : ℕ → Cochain V)
    (hu : PartialLift T d d u) (v : V) (B : Finset V)
    (hv : v ∉ B) (hsub : insert v B ⊆ τ) (i : ℕ) (hi : i+B.card≤d) :
    splitEval (u i) v B=u (i+B.card) {v} {v} := by
  classical
  induction B using Finset.induction_on generalizing i with
  | empty => simp [splitEval]
  | insert a B ha ih =>
    have hv' : v ∉ B := fun h => hv (mem_insert_of_mem h)
    have hva : v ≠ a := fun h => hv (h ▸ mem_insert_self v B)
    have hi' : i+1+B.card ≤ d := by rw [card_insert_of_notMem ha] at hi; omega
    rw [splitEval_insert (u i) v a B ha]
    have h1 : halfEval (norm (u i)) v a B =
        halfEval (delta (restrictFacet (u (i+1)) τ)) v a B := by
      apply halfEval_congr (τ:=τ) _ hsub
      intro s hs t ht'
      rw [restrictFacet_delta hs ht',hu.2.2 i (by omega) s (hT τ ht s hs) t (hT τ ht t ht')]
    rw [h1,halfEval_delta _ (restrictFacet_relative hT ht (hu.1 _ (by omega))) _ _ _ hv' ha hva]
    have hsub' : insert v B ⊆ τ :=
      (insert_subset_insert v (subset_insert a B)).trans hsub
    have h2 : splitEval (restrictFacet (u (i+1)) τ) v B=splitEval (u (i+1)) v B := by
      apply splitEval_congr (τ:=τ) _ hsub'
      intro s hs t ht'
      simp [restrictFacet,hs,ht']
    rw [h2,ih hv' hsub' (i+1) hi',card_insert_of_notMem ha]
    congr 1
    omega

theorem lift_of_localTrace (T : Set (Finset V)) (d : ℕ) (hT : ClosedFaces T)
    (u : ℕ → Cochain V) (hu : PartialLift T d d u)
    (htrace : ∀ v, {v} ∈ T → ∃ B, v ∉ B ∧ insert v B ∈ T ∧ B.card=d ∧ splitEval (u 0) v B=1) :
    DiagonalData T u d := by
  refine ⟨fun i hi => (hu.1 i hi).1,hu.2.1,hu.2.2,?_⟩
  intro v hv
  obtain ⟨B,hvB,hB,hcard,he⟩ := htrace v hv
  have h := splitEval_partialLift T hT hB d u hu v B hvB (by rfl) 0 (by omega)
  rwa [he,zero_add,hcard,eq_comm] at h

end LocalEval

end TopComb.BorelDiagonal
