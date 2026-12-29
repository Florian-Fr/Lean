module

public import TopComb.Elser.Basic

/-! # Cancellation outside a connected component -/

@[expose] public section
noncomputable section
namespace TopComb.Elser
open Finset
open scoped Classical

variable {V E : Type}
variable {G : Graph V E} {D : Finset E} {A U W : Finset V} {x y : V} {e : E}

theorem split_sum [DecidableEq E] (he : e ∈ D) (f : Finset E → ℤ) :
    ∑ B ∈ D.powerset, (-1:ℤ)^#B * f B =
      (∑ B ∈ (D.erase e).powerset, (-1:ℤ)^#B * f B) -
      ∑ B ∈ (D.erase e).powerset, (-1:ℤ)^#B * f (insert e B) := by
  conv_lhs => rw [← insert_erase he,sum_powerset_insert (notMem_erase _ _)]
  rw [sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun B hB => ?_
  rw [card_insert_of_notMem (fun h => notMem_erase _ _ (mem_powerset.mp hB h)),pow_succ]
  ring

theorem component_inside (hD : D ⊆ G.e)
    (ha : ∀ a ∈ G.e, G.l a ∈ W ∨ G.r a ∈ W) :
    G.Component D W ↔ G.Nucleus W D := by
  constructor
  · rintro ⟨hn,hj,hf⟩
    refine ⟨hn,hj,fun a h => ?_,ha⟩
    rcases ha a (hD h) with hx|hy
    · exact ⟨hx,(hf a h).mp hx⟩
    exact ⟨(hf a h).mpr hy,hy⟩
  · exact fun h => ⟨h.1,h.2.1,fun a ha =>
      iff_of_true (h.2.2.1 a ha).1 (h.2.2.1 a ha).2⟩

theorem component_outside [DecidableEq E] (hl : G.l e ∉ W) (hr : G.r e ∉ W) :
    G.Component (insert e D) W ↔ G.Component D W := by
  constructor
  · rintro ⟨hn,hj,hf⟩
    refine ⟨hn,?_,fun a ha => hf a (mem_insert_of_mem ha)⟩
    intro x hx y hy P hp
    have h : G.Flat (insert e D) (fun z => z ∈ W ∧ P z) := by
      intro a ha
      rcases mem_insert.mp ha with rfl|hd
      · simp [hl,hr]
      exact and_congr (hf a ha) (hp a hd)
    simpa [hx,hy] using hj _ hx _ hy _ h
  · rintro ⟨hn,hj,hf⟩
    refine ⟨hn,fun x hx y hy P h => hj x hx y hy P
      (fun a ha => h a (mem_insert_of_mem ha)),?_⟩
    intro a ha
    rcases mem_insert.mp ha with rfl|hd
    · exact iff_of_false hl hr
    exact hf _ hd

theorem weight_component (G : Graph V E) (W : Finset V) :
    G.weight W = ∑ D ∈ G.e.powerset,
      (-1:ℤ)^#D * if G.Component D W then 1 else 0 := by
  by_cases h : ∀ a ∈ G.e, G.l a ∈ W ∨ G.r a ∈ W
  · refine sum_congr rfl fun D hD => ?_
    rw [component_inside (mem_powerset.mp hD) h]
    split <;> simp
  have hn (D) : ¬ G.Nucleus W D := fun hx => h hx.2.2.2
  push Not at h
  obtain ⟨a,ha,hl,hr⟩ := h
  rw [split_sum ha]
  simp only [Graph.weight,hn,ite_false,sum_const_zero,component_outside hl hr,sub_self]


/-- Number of components of D containing all marked vertices. -/
def Graph.mass (G : Graph V E) (D : Finset E) (U : Finset V) : ℤ :=
  ∑ W ∈ G.v.powerset, if U ⊆ W ∧ G.Component D W then 1 else 0

theorem beta_mass (G : Graph V E) (U : Finset V) :
    G.beta U = (-1:ℤ)^(#G.v+1) *
      ∑ D ∈ G.e.powerset, (-1:ℤ)^#D * G.mass D U := by
  unfold Graph.beta Graph.mass
  simp only [mul_sum,weight_component]
  rw [sum_comm (s := G.e.powerset)]
  refine sum_congr rfl fun W _ => ?_
  split
  next h => simp [h,mul_sum]
  next h => simp [h]

/-- Component of a vertex in a spanning subgraph. -/
def Graph.part (G : Graph V E) (D : Finset E) (x : V) :=
  G.v.filter fun y => G.Link D x y

theorem part_mem (hx : x ∈ G.v) (D) : x ∈ G.part D x :=
  mem_filter.mpr ⟨hx,link_refl G D x⟩

theorem part_component (hx : x ∈ G.v) (hD : D ⊆ G.e) :
    G.Component D (G.part D x) := by
  refine ⟨⟨x,part_mem hx D⟩,fun u hu w hw =>
    (mem_filter.mp hu).2.symm.trans (mem_filter.mp hw).2,?_⟩
  intro a ha
  obtain ⟨hl,hr⟩ := G.ends _ (hD ha)
  simp only [Graph.part,mem_filter,hl,hr,true_and]
  exact ⟨fun h => h.trans (link_edge G ha),fun h => h.trans (link_edge G ha).symm⟩

theorem mass_sole (hx : x ∈ G.v) (hD : D ⊆ G.e) : G.mass D {x} = 1 := by
  unfold Graph.mass
  rw [sum_eq_single_of_mem (G.part D x) (mem_powerset.mpr (filter_subset _ _))]
  · rw [ite_eq_left ⟨singleton_subset_iff.mpr (part_mem hx D),part_component hx hD⟩]
  intro W _ hne
  apply ite_eq_right
  rintro ⟨h,hc⟩
  exact hne (component_unique (singleton_subset_iff.mp h) (part_mem hx D) hc (part_component hx hD))

theorem beta_single (hx : x ∈ G.v) (he : G.e.Nonempty) : G.beta {x} = 0 := by
  obtain ⟨a,ha⟩ := he
  rw [beta_mass,split_sum ha]
  have heq (B) (hb : B ∈ (G.e.erase a).powerset) :
      (-1:ℤ)^#B * G.mass B {x} = (-1:ℤ)^#B * G.mass (insert a B) {x} := by
    have h := (mem_powerset.mp hb).trans (erase_subset _ _)
    rw [mass_sole hx h,mass_sole hx (insert_subset ha h)]
  rw [sum_congr rfl heq,sub_self,mul_zero]

theorem beta_loop (ha : e ∈ G.e) (hl : G.l e = G.r e) (U : Finset V) : G.beta U = 0 := by
  have he (B : Finset E) (P) : G.Flat (insert e B) P ↔ G.Flat B P := by
    simp [Graph.Flat,hl]
  have he' (B : Finset E) : G.mass (insert e B) U = G.mass B U := by
    refine sum_congr rfl fun W _ => ite_congr ?_ (fun _ => rfl) (fun _ => rfl)
    simp only [Graph.Component,Graph.Joined,Graph.Link,he]
  rw [beta_mass,split_sum ha]
  simp only [he',sub_self,mul_zero]

end TopComb.Elser
