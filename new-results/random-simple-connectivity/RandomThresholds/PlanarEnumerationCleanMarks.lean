import RandomThresholds.PlanarEnumerationCleanLeaf
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open scoped BigOperators
variable {V W : Type} [DecidableEq V] [DecidableEq W]

noncomputable def duplicateVertices (A : Finset V) (lab : V→W) : Finset V := by
  classical
  exact A.filter (fun v => ∃ w∈A, v≠w ∧ lab v=lab w)

theorem mem_duplicateVertices (A : Finset V) (lab : V→W) (v : V) :
    v∈duplicateVertices A lab ↔ v∈A ∧ ∃ w∈A, v≠w ∧ lab v=lab w := by
  classical
  simp [duplicateVertices]

/-- All non-singleton fibers together contain at most twice the
vertex-identification deficit. -/
theorem duplicateVertices_card (A : Finset V) (lab : V→W) :
    (duplicateVertices A lab).card ≤ 2*(A.card-(A.image lab).card) := by
  classical
  let D := duplicateVertices A lab
  have hd : D⊆A := fun _ hv => ((mem_duplicateVertices A lab _).mp hv).1
  have hf : ∀ w∈A.image lab, ((D.filter (fun v => lab v=w)).card)+2 ≤ 2*((A.filter (fun v => lab v=w)).card) := by
    intro w hw
    obtain ⟨v,hv,hvw⟩ := mem_image.mp hw
    have hpos : 0 < (A.filter (fun v => lab v=w)).card :=
      card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,hvw⟩⟩
    have hle : (D.filter (fun v => lab v=w)).card ≤ (A.filter (fun v => lab v=w)).card :=
      card_le_card (fun x hx => mem_filter.mpr ⟨hd (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
    by_cases hz : (D.filter (fun v => lab v=w)).card=0
    · omega
    · obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
      obtain ⟨haD,haw⟩ := mem_filter.mp ha
      obtain ⟨haA,b,hb,hn,hab⟩ := (mem_duplicateVertices A lab a).mp haD
      have h2 : ({a,b}:Finset V)⊆A.filter (fun v => lab v=w) :=
        insert_subset_iff.mpr ⟨mem_filter.mpr ⟨haA,haw⟩,
          singleton_subset_iff.mpr (mem_filter.mpr ⟨hb,hab.symm.trans haw⟩)⟩
      have hcard := card_le_card h2
      rw [card_pair hn] at hcard
      omega
  have hh := sum_le_sum hf
  rw [sum_add_distrib,← mul_sum,sum_const_nat (fun _ _ => rfl)] at hh
  have hD : D.card = ∑ w∈A.image lab, (D.filter (fun v => lab v=w)).card :=
    card_eq_sum_card_fiberwise (fun v hv => mem_image_of_mem lab (hd hv))
  rw [← hD,← card_eq_sum_card_image] at hh
  change D.card ≤ 2*(A.card-(A.image lab).card)
  rw [hD]
  omega

#print axioms duplicateVertices_card

section
variable {L : Type} [LinearOrder L] [Fintype L]

/-- Select one genuine incident triangular mark for each duplicate-label
vertex, in addition to supplied auxiliary marked faces. -/
theorem cleanLeafRoles_exists {n : ℕ} (X : AbstractSimplicialComplex (Fin n))
    (S : PC L) (hS : S.IsCombinatorialSphere 2) (aux : Finset (Finset L))
    (lab : L→Fin n)
    (haux : ∀ f∈S, f.card=3 → f∉aux → (f.image lab).card=3 ∧ f.image lab∈X) :
    ∃ M : Finset (Finset L), aux⊆M ∧ CleanLeafRoles X S M lab ∧
      M.card ≤ aux.card + 2*((Set.toFinite S.vertices).toFinset.card -
        ((Set.toFinite S.vertices).toFinset.image lab).card) := by
  classical
  let A := (Set.toFinite S.vertices).toFinset
  let D := duplicateVertices A lab
  have hfac : ∀ v : D, ∃ f∈S, f.card=3 ∧ v.val∈f := by
    intro v
    have hv : v.val∈S.vertices := by
      have hv' := ((mem_duplicateVertices A lab v.val).mp v.property).1
      simpa [A] using hv'
    obtain ⟨f,hf,hle,hc⟩ := hS.isPure.exists_coface hv
    exact ⟨f,hf,hc,singleton_subset_iff.mp hle⟩
  choose mark hmark using hfac
  let M := aux∪D.attach.image mark
  have hm : aux⊆M := subset_union_left
  refine ⟨M,hm,⟨?_,?_⟩,?_⟩
  · intro v hv w hw hn he
    have hv' : v∈D := (mem_duplicateVertices A lab v).mpr
      ⟨by simpa [A] using hv,w,by simpa [A] using hw,hn,he⟩
    let a : D := ⟨v,hv'⟩
    refine ⟨mark a,mem_union.mpr (Or.inr (mem_image.mpr ⟨a,mem_attach _ _,rfl⟩)),?_⟩
    exact hmark a
  · intro f hf hc hn
    exact haux f hf hc (fun h => hn (hm h))
  · have hle := card_union_le aux (D.attach.image mark)
    have hcard := card_image_le (f:=mark) (s:=D.attach)
    rw [card_attach] at hcard
    have hD := duplicateVertices_card A lab
    change M.card ≤ aux.card + 2*(A.card-(A.image lab).card)
    change M.card ≤ aux.card +(D.attach.image mark).card at hle
    change D.card ≤ 2*(A.card-(A.image lab).card) at hD
    omega

end
#print axioms cleanLeafRoles_exists
end RandomThresholds.PlanarEnumeration
