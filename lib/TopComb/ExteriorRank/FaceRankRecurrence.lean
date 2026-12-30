module

public import TopComb.ExteriorRank.ConicContraction

@[expose] public section

/-!
# A face rank recurrence

Faces `Face S n` and vertices `Vertex S` of a down-closed family `S`, the face numbers
`faceCount S n`, and the identity `∑ v, faceCount (Link S {v}) n = (n + 1) · faceCount S (n + 1)`
(`sum_link_faceCount`).

The coefficient sequences `coeffA`, `coeffB` are defined from the rank amplification constant
`gamma`. `additive_face_rank_from_link_recurrence`: if a quantity satisfies the link recurrence
with constant `gamma`, then it is at least `coeffA n · f_n - coeffB n · f_{n-1}`, by induction on
the face numbers.
-/

noncomputable section
open Finset Finsupp TopComb.SetChain
open scoped BigOperators Classical

noncomputable section
open Finset
open scoped BigOperators Classical
namespace TopComb.ExteriorRank

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- The faces of `S` with `n` vertices. -/
abbrev Face (S : Set (Finset α)) (n : ℕ) :=
  {s : Finset α // s∈S ∧ s.card=n}

/-- The vertices of `S`: the `v` with `{v} ∈ S`. -/
abbrev Vertex (S : Set (Finset α)) :=
  {v : α // ({v}:Finset α)∈S}

noncomputable instance faceFintype (S : Set (Finset α)) (n : ℕ) : Fintype (Face S n) :=
  Fintype.ofFinite _

noncomputable instance vertexFintype (S : Set (Finset α)) : Fintype (Vertex S) :=
  Fintype.ofFinite _

/-- The number of faces of `S` with `n` vertices. -/
def faceCount (S : Set (Finset α)) (n : ℕ) : ℕ :=
  Fintype.card (Face S n)

omit [Fintype α] in
lemma link_singleton_iff (S : Set (Finset α)) (v : α) (R : Finset α) :
    R∈Link S {v} ↔ v∉R ∧ insert v R∈S := by
  simp [Link,Finset.singleton_union]

lemma sigmaSubtype_ext {ι β : Type*} {P : ι → β → Prop}
    {a b : Σ i, {x : β // P i x}} (h : a.1=b.1) (he : a.2.val=b.2.val) : a=b := by
  rcases a with ⟨i,x⟩
  rcases b with ⟨j,y⟩
  change i=j at h
  subst j
  have he' : x=y := Subtype.ext he
  subst y
  rfl

/-- Distinguished-vertex face incidence; works for arbitrary down-closed
simplicial families, not just clique complexes. -/
def faceLinkEquiv (S : Set (Finset α))
    (hS : ∀ s∈S,∀ t⊆s,t∈S) (n : ℕ) :
    (Σ v : Vertex S, Face (Link S {v.val}) n) ≃
    (Σ P : Face S (n+1), {v : α // v∈P.val}) where
  toFun x := by
    rcases x with ⟨v,R⟩
    obtain ⟨hv,hR⟩ := (link_singleton_iff S v.val R.val).mp R.property.1
    exact ⟨⟨insert v.val R.val,hR,by rw [Finset.card_insert_of_notMem hv,R.property.2]⟩,
      ⟨v.val,Finset.mem_insert_self _ _⟩⟩
  invFun x := by
    rcases x with ⟨P,v⟩
    have hvS : ({v.val}:Finset α)∈S :=
      hS P.val P.property.1 _ (Finset.singleton_subset_iff.mpr v.property)
    exact ⟨⟨v.val,hvS⟩,
      ⟨P.val.erase v.val,(link_singleton_iff _ _ _).mpr
        ⟨Finset.notMem_erase _ _,by rw [Finset.insert_erase v.property]; exact P.property.1⟩,
        by rw [Finset.card_erase_of_mem v.property,P.property.2]; omega⟩⟩
  left_inv := by
    rintro ⟨v,R⟩
    have hv := ((link_singleton_iff S v.val R.val).mp R.property.1).1
    simp only
    apply sigmaSubtype_ext
    · rfl
    · exact Finset.erase_insert hv
  right_inv := by
    rintro ⟨P,v⟩
    simp only
    have hp := Finset.insert_erase v.property
    apply sigmaSubtype_ext
    · exact Subtype.ext hp
    · rfl

/-- Count every simplex once for each distinguished vertex. -/
theorem sum_link_faceCount (S : Set (Finset α))
    (hS : ∀ s∈S,∀ t⊆s,t∈S) (n : ℕ) :
    (∑ v : Vertex S, faceCount (Link S {v.val}) n) =
      (n+1)*faceCount S (n+1) := by
  have he := Fintype.card_congr (faceLinkEquiv S hS n)
  rw [Fintype.card_sigma,Fintype.card_sigma] at he
  change (∑ v : Vertex S, Fintype.card (Face (Link S {v.val}) n)) = _
  rw [he]
  calc
    _ = ∑ P : Face S (n+1), (n+1) := by
      apply Finset.sum_congr rfl
      intro P _
      rw [Fintype.card_coe,P.property.2]
    _ = _ := by simp [faceCount,mul_comm]

omit [LinearOrder α] in
lemma vertexCount_eq_faceCount (S : Set (Finset α)) :
    Fintype.card (Vertex S) = faceCount S 1 := by
  classical
  refine Fintype.card_congr
    { toFun := fun v => ⟨{v.val},v.property,by simp⟩
      invFun := fun P =>
        let v := Classical.choose (Finset.card_eq_one.mp P.property.2)
        ⟨v,by
          have he := Classical.choose_spec (Finset.card_eq_one.mp P.property.2)
          change P.val = {v} at he
          rw [← he]
          exact P.property.1⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro v
    apply Subtype.ext
    have he := Classical.choose_spec (Finset.card_eq_one.mp
      (show ({v.val}:Finset α).card=1 by simp))
    exact Finset.singleton_injective he.symm
  · intro P
    apply Subtype.ext
    exact (Classical.choose_spec (Finset.card_eq_one.mp P.property.2)).symm

/-- The rank amplification constant: two symmetrized factors, d²
anchor dictionary size and two cross-resultant factors. -/
def gamma (d : ℕ) : ℕ := 2*d^2*(Nat.choose (2*d-2) (d-1))^2

lemma gamma_pos {d : ℕ} (hd : 2≤d) : 0 < gamma d := by
  unfold gamma
  have hc : 0 < Nat.choose (2*d-2) (d-1) := Nat.choose_pos (by omega)
  positivity

lemma gamma_ge {d : ℕ} (hd : 2≤d) : 3*(d-1) ≤ gamma d := by
  have hc : 1 ≤ Nat.choose (2*d-2) (d-1) := Nat.choose_pos (by omega)
  have hpow : 1 ≤ (Nat.choose (2*d-2) (d-1))^2 := by
    have hpos : 0 < (Nat.choose (2*d-2) (d-1))^2 := by positivity
    omega
  have h1 : 2*d^2 ≤ gamma d := by
    unfold gamma
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hh : 3*(d-1) ≤ 2*d^2 := by
    have hsq : 2*d≤d*d := Nat.mul_le_mul_right d hd
    rw [pow_two]
    omega
  exact hh.trans h1

/-- The coefficient sequence `A`: `A₀ = 0`, `A₁ = 1`, `A_{n+2} = (n + 2) / γ_{n+2} · A_{n+1}`. -/
def coeffA : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n+2 => (n+2:ℝ)/(gamma (n+2):ℝ)*coeffA (n+1)

/-- The coefficient sequence `B`: `B₀ = 0`, `B₁ = 2`, `B_{n+2} = 2 + (n + 1) / γ_{n+2} ·
B_{n+1}`. -/
def coeffB : ℕ → ℝ
  | 0 => 0
  | 1 => 2
  | n+2 => 2+(n+1:ℝ)/(gamma (n+2):ℝ)*coeffB (n+1)

theorem coeffA_pos (d : ℕ) (hd : 0<d) : 0 < coeffA d := by
  induction d with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero => norm_num [coeffA]
    | succ d =>
      have h := ih (by omega)
      have HG : 0<(gamma (d+2):ℝ) := by exact_mod_cast gamma_pos (by omega : 2≤d+2)
      rw [show d+1+1=d+2 by omega,coeffA]
      positivity

theorem coeffB_bounds (d : ℕ) (hd : 0<d) : 0≤coeffB d ∧ coeffB d≤3 := by
  induction d with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero => norm_num [coeffB]
    | succ d =>
      obtain ⟨h₀,h₁⟩ := ih (by omega)
      have hg : 0<(gamma (d+2):ℝ) := by exact_mod_cast gamma_pos (by omega : 2≤d+2)
      have hnum : 3*((d:ℝ)+1)≤(gamma (d+2):ℝ) := by
        have h := gamma_ge (by omega : 2≤d+2)
        have he : d+2-1=d+1 := by omega
        rw [he] at h
        exact_mod_cast h
      rw [show d+1+1=d+2 by omega,coeffB]
      constructor
      · positivity
      · have hmul := mul_le_mul_of_nonneg_left h₁ (by positivity : 0≤(d+1:ℝ)/(gamma (d+2):ℝ))
        have hk : ((d:ℝ)+1)/(gamma (d+2):ℝ)*3 ≤ 1 := by
          rw [div_mul_eq_mul_div]
          apply (div_le_iff₀ hg).mpr
          linarith only [hnum]
        linarith only [hmul,hk]

/-- Face-count induction with the exact link recurrence. The predicate G
represents any class of admissible forms, including varying base fields. -/
theorem additive_face_rank_from_link_recurrence
    (G : ℕ → Set (Finset α) → ℕ → Prop)
    (hbase : ∀ S r, (∀ s∈S,∀ t⊆s,t∈S) → G 1 S r →
      (faceCount S 1:ℝ)-2*(faceCount S 0:ℝ)≤(r:ℝ))
    (hstep : ∀ d S r, (∀ s∈S,∀ t⊆s,t∈S) → G (d+2) S r →
      ∃ rv : Vertex S → ℕ,
        (∀ v, G (d+1) (Link S {v.val}) (rv v)) ∧
        (∑ v,rv v) ≤ gamma (d+2)*(r+2*faceCount S (d+1))) :
    ∀ d, 0<d → ∀ S r, (∀ s∈S,∀ t⊆s,t∈S) → G d S r →
      coeffA d*(faceCount S d:ℝ)-coeffB d*(faceCount S (d-1):ℝ)≤(r:ℝ) := by
  intro d
  induction d with
  | zero => intro h; omega
  | succ d ih =>
    intro hd S r hS hG
    cases d with
    | zero =>
      simpa [coeffA,coeffB] using hbase S r hS hG
    | succ d =>
      obtain ⟨rv,hv,hr⟩ := hstep d S r hS hG
      have hlow : ∀ v : Vertex S,
          coeffA (d+1)*(faceCount (Link S {v.val}) (d+1):ℝ) -
            coeffB (d+1)*(faceCount (Link S {v.val}) d:ℝ) ≤ (rv v:ℝ) := by
        intro v
        have h := ih (by omega : 0<d+1) (Link S {v.val}) (rv v)
          (link_down S _ hS) (hv v)
        simpa only [Nat.add_sub_cancel] using h
      have hsum := Finset.sum_le_sum (fun v (_ : v∈(Finset.univ : Finset (Vertex S))) => hlow v)
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum] at hsum
      have hA : (∑ v : Vertex S,(faceCount (Link S {v.val}) (d+1):ℝ)) =
          (d+2:ℝ)*(faceCount S (d+2):ℝ) := by exact_mod_cast sum_link_faceCount S hS (d+1)
      have hB : (∑ v : Vertex S,(faceCount (Link S {v.val}) d:ℝ)) =
          (d+1:ℝ)*(faceCount S (d+1):ℝ) := by exact_mod_cast sum_link_faceCount S hS d
      rw [hA,hB] at hsum
      have hr' : (∑ v : Vertex S,(rv v:ℝ))≤
          (gamma (d+2):ℝ)*((r:ℝ)+2*(faceCount S (d+1):ℝ)) := by exact_mod_cast hr
      have htotal := hsum.trans hr'
      have hg : 0<(gamma (d+2):ℝ) := by exact_mod_cast gamma_pos (by omega : 2≤d+2)
      have hdiv : (coeffA (d+1)*((d+2:ℝ)*(faceCount S (d+2):ℝ)) -
          coeffB (d+1)*((d+1:ℝ)*(faceCount S (d+1):ℝ))) / (gamma (d+2):ℝ) ≤
          (r:ℝ)+2*(faceCount S (d+1):ℝ) :=
        (div_le_iff₀ hg).mpr (by simpa only [mul_comm ((r:ℝ)+2*(faceCount S (d+1):ℝ))] using htotal)
      rw [show d+1+1=d+2 by omega,coeffA,coeffB,show d+2-1=d+1 by omega]
      calc
        _ = (coeffA (d+1)*((d+2:ℝ)*(faceCount S (d+2):ℝ)) -
          coeffB (d+1)*((d+1:ℝ)*(faceCount S (d+1):ℝ))) / (gamma (d+2):ℝ) -
          2*(faceCount S (d+1):ℝ) := by ring
        _ ≤ _ := by linarith only [hdiv]

end TopComb.ExteriorRank
