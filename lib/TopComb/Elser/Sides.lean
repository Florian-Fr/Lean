module

public import TopComb.Elser.Drop

/-! # Sides of a vertex separation -/

@[expose] public section
noncomputable section
namespace TopComb.Elser
open Finset
open scoped Classical

variable {V E : Type}

variable {G : Graph V E} {D : Finset E} {A U W : Finset V} {x y : V} {e : E}

theorem nb_symm (h : x ∈ G.nb y) : y ∈ G.nb x := by
  obtain ⟨_,a,ha,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := mem_filter.mp h
  · exact nb_l ha
  · exact nb_r ha

theorem nb_mem (h : x ∈ G.nb y) : x ∈ G.v := (mem_filter.mp h).1

theorem nb_drop {z : V} : y ∈ (G.drop z).nb x ↔ y ∈ G.nb x ∧ x ≠ z ∧ y ≠ z := by
  constructor
  · intro h
    have hx := (mem_erase.mp (nb_mem (nb_symm h))).1
    have hy := (mem_erase.mp (nb_mem h)).1
    obtain ⟨_,a,ha,he⟩ := mem_filter.mp h
    exact ⟨mem_filter.mpr ⟨(mem_erase.mp (nb_mem h)).2,a,(mem_filter.mp ha).1,he⟩,hx,hy⟩
  · rintro ⟨h,hx,hy⟩
    obtain ⟨hv,a,ha,he⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨hy,hv⟩,a,mem_filter.mpr ⟨ha,?_⟩,he⟩
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [hx,hy]

theorem Graph.Conn.propagate (hg : G.Conn) {P : V → Prop} (hx : x ∈ G.v) (hp : P x)
    (h : ∀ u, P u → ∀ v ∈ G.nb u, P v) (hy : y ∈ G.v) : P y :=
  (hg x hx y hy P fun _ ha => ⟨fun hu => h _ hu _ (nb_r ha),fun hv => h _ hv _ (nb_l ha)⟩).mp hp

/-- A nonempty union of components after deletion of x. -/
structure Graph.Side (G : Graph V E) (x : V) (A : Finset V) : Prop where
  base : x ∈ G.v
  ne : A.Nonempty
  sub : A ⊆ (G.drop x).v
  closed : ∀ u ∈ A, ∀ v ∈ G.nb u, v ≠ x → v ∈ A

/-- A cut vertex. -/
def Graph.Cut (G : Graph V E) (x : V) := x ∈ G.v ∧ ¬ (G.drop x).Conn

/-- The marked vertices meet every component after any one vertex is removed. -/
def Graph.Hits (G : Graph V E) (U : Finset V) :=
  ∀ ⦃x A⦄, G.Side x A → ∃ u ∈ U, u ∈ A

theorem Graph.Side.out (ha : G.Side x A) : x ∉ A :=
  fun h => (mem_erase.mp (ha.sub h)).1 rfl

theorem Graph.Side.mem (ha : G.Side x A) (h : y ∈ A) : y ∈ G.v :=
  (mem_erase.mp (ha.sub h)).2

theorem Graph.Side.all (ha : G.Side x A) (hc : (G.drop x).Conn) : (G.drop x).v ⊆ A := by
  obtain ⟨z,hz⟩ := ha.ne
  exact fun _ hv => hc.propagate (P := (· ∈ A)) (ha.sub hz) hz
    (fun u hu v h => ha.closed u hu v (nb_drop.mp h).1 (nb_drop.mp h).2.2) hv

theorem Graph.Side.adj (ha : G.Side x A) (hc : G.Conn) : ∃ v ∈ G.nb x, v ∈ A := by
  by_contra! hn
  obtain ⟨z,hz⟩ := ha.ne
  refine ha.out (hc.propagate (P := (· ∈ A)) (ha.mem hz) hz ?_ ha.base)
  exact fun u hu v h => ha.closed u hu v h (by rintro rfl; exact hn u (nb_symm h) hu)

theorem Graph.Cut.avoid (hx : G.Cut x) (y : V) : ∃ A, G.Side x A ∧ y ∉ A := by
  have hn := hx.2
  unfold Graph.Conn Graph.Joined Graph.Link at hn
  push Not at hn
  obtain ⟨u,hu,v,hv,P,hp,he⟩ := hn
  let A := (G.drop x).v.filter fun z => ¬ (P z ↔ P y)
  refine ⟨A,⟨hx.1,?_,filter_subset _ _,?_⟩,fun h => (mem_filter.mp h).2 Iff.rfl⟩
  · by_cases h : P u ↔ P y
    · exact ⟨v,mem_filter.mpr ⟨hv,fun h' => by tauto⟩⟩
    exact ⟨u,mem_filter.mpr ⟨hu,h⟩⟩
  · intro a ha b hb hbx
    have hh := nb_drop.mpr ⟨hb,(mem_erase.mp (mem_filter.mp ha).1).1,hbx⟩
    refine mem_filter.mpr ⟨nb_mem hh,fun heq => (mem_filter.mp ha).2 (Iff.trans ?_ heq)⟩
    obtain ⟨_,e,he,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := mem_filter.mp hh
    · exact hp e he
    exact (hp e he).symm

theorem Graph.Side.within (ha : G.Side x A) (hb : G.Side y W) (hg : G.Conn)
    (hy : y ∈ A) (hx : x ∉ W) : W ⊆ A := by
  intro z hz
  by_contra hn
  have hp : ∀ u, u ∈ W ∧ u ∉ A → ∀ v ∈ G.nb u, v ∈ W ∧ v ∉ A := by
    rintro u ⟨hu,hu'⟩ v hv
    have hn : v ∉ A := fun h => hu' (ha.closed v h u (nb_symm hv)
      (by rintro rfl; contradiction))
    exact ⟨hb.closed u hu v hv (by rintro rfl; contradiction),hn⟩
  exact hx (hg.propagate (P := fun u => u ∈ W ∧ u ∉ A)
    (hb.mem hz) ⟨hz,hn⟩ hp ha.base).1

end TopComb.Elser
