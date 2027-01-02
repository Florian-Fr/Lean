import TopComb.TriangulatedSurfaces.Basic
import TopComb.TriangulatedSurfaces.Numbers
import TopComb.TriangulatedSurfaces.OrientationType
import TopComb.Nerve.Circular.Basic
import TopComb.Nerve.Gluing
import Mathlib.GroupTheory.Perm.Basic

open PreAbstractSimplicialComplex TopComb.Pseudomanifold TopComb.TriangulatedSurfaces

namespace HananiTutteGenusThree.Ribbon

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false

variable {D V E F : Type} [DecidableEq D] [DecidableEq V] [DecidableEq E] [DecidableEq F]

/-- Explicit cyclic coordinates on a permutation fibre of length at least two. -/
structure CycleCoordinates {U : Type*} (p : Equiv.Perm D) (u : D → U) (x : U) where
  n : Nat
  pos : Fin (n+2) → D
  inj : Function.Injective pos
  cover : ∀ d, u d = x ↔ ∃ i, pos i = d
  succ : ∀ i, p (pos i) = pos (i+1)

/-- A finite loopless rotation system, including explicit cyclic coordinates for each vertex
and each face. Parallel edges are allowed; individual edges have exactly two darts. -/
structure RibbonData (D V E F : Type) [DecidableEq D] where
  next : Equiv.Perm D
  rev : Equiv.Perm D
  vertex : D → V
  edge : D → E
  face : D → F
  rev_rev : ∀ d, rev (rev d) = d
  vertex_next : ∀ d, vertex (next d) = vertex d
  vertex_rev_ne : ∀ d, vertex (rev d) ≠ vertex d
  edge_fibre : ∀ d a, edge a = edge d ↔ a = d ∨ a = rev d
  edge_surj : Function.Surjective edge
  face_next_rev : ∀ d, face (next (rev d)) = face d
  vertex_cycle : ∀ v, CycleCoordinates next vertex v
  face_cycle : ∀ f, CycleCoordinates (rev.trans next) face f

section AlternatingCycle

variable {ι : Type*} [DecidableEq ι]

/-- A subdivision cycle, obtained by alternating two disjoint copies of a cyclic index. -/
theorem alternating_cycle {n : Nat} (a b : Fin (n+2) → ι)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ i j, a i ≠ b j) (K : PreAbstractSimplicialComplex ι)
    (hK : ∀ s, s ∈ K ↔ s.Nonempty ∧ ∃ i : Fin (n+2),
      s ⊆ {a i,b i} ∨ s ⊆ {b i,a (i+1)}) : IsCycleComplex K := by
  let ev (i : Fin (n+2)) : Fin (2*n+1+3) := ⟨2*i.val,by omega⟩
  let od (i : Fin (n+2)) : Fin (2*n+1+3) := ⟨2*i.val+1,by omega⟩
  let idx (j : Fin (2*n+1+3)) : Fin (n+2) := ⟨j.val/2,by omega⟩
  let c (j : Fin (2*n+1+3)) : ι :=
    if j.val%2=0 then a (idx j) else b (idx j)
  have hidxE (i : Fin (n+2)) : idx (ev i) = i := by
    apply Fin.ext
    change (2*i.val)/2 = i.val
    omega
  have hidxO (i : Fin (n+2)) : idx (od i) = i := by
    apply Fin.ext
    change (2*i.val+1)/2 = i.val
    omega
  have hEv (i : Fin (n+2)) : c (ev i) = a i := by
    have h : (ev i).val%2=0 := by change (2*i.val)%2=0; omega
    simp [c,h,hidxE]
  have hOd (i : Fin (n+2)) : c (od i) = b i := by
    have h : ¬ (od i).val%2=0 := by change ¬ (2*i.val+1)%2=0; omega
    simp [c,h,hidxO]
  have hE1 (i : Fin (n+2)) : ev i + 1 = od i := by
    apply Fin.ext
    rw [Fin.val_add]
    simp only [Fin.val_one,ev,od]
    rw [Nat.mod_eq_of_lt (by omega)]
  have hO1 (i : Fin (n+2)) : od i + 1 = ev (i+1) := by
    apply Fin.ext
    rw [Fin.val_add]
    simp only [Fin.val_one,ev,od,Fin.val_add]
    have hi := i.isLt
    by_cases h : i.val+1 < n+2
    · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hh : i.val+1=n+2 := by omega
      have he : 2*i.val+1+1=2*n+1+3 := by omega
      rw [hh,he,Nat.mod_self,Nat.mod_self]
  have hRep (j : Fin (2*n+1+3)) : j = ev (idx j) ∨ j = od (idx j) := by
    by_cases h : j.val%2=0
    · left
      apply Fin.ext
      change j.val=2*(j.val/2)
      omega
    · right
      apply Fin.ext
      change j.val=2*(j.val/2)+1
      omega
  refine ⟨2*n+1,c,?_,?_⟩
  · intro i j h
    rcases hRep i with hi|hi <;> rcases hRep j with hj|hj
    · rw [hi,hj,hEv,hEv] at h
      exact hi.trans ((congrArg ev (ha h)).trans hj.symm)
    · rw [hi,hj,hEv,hOd] at h
      exact False.elim (hab _ _ h)
    · rw [hi,hj,hOd,hEv] at h
      exact False.elim (hab _ _ h.symm)
    · rw [hi,hj,hOd,hOd] at h
      exact hi.trans ((congrArg od (hb h)).trans hj.symm)
  · intro s
    rw [hK]
    constructor
    · rintro ⟨hs,i,hi|hi⟩
      · refine ⟨hs,ev i,?_⟩
        rw [hE1,hEv,hOd]
        exact hi
      · refine ⟨hs,od i,?_⟩
        rw [hO1,hOd,hEv]
        exact hi
    · rintro ⟨hs,j,hj⟩
      rcases hRep j with he|ho
      · refine ⟨hs,idx j,Or.inl ?_⟩
        rw [he,hE1,hEv,hOd] at hj
        exact hj
      · refine ⟨hs,idx j,Or.inr ?_⟩
        rw [ho,hO1,hOd,hEv] at hj
        exact hj

end AlternatingCycle

namespace RibbonData

variable (R : RibbonData D V E F)

@[simp] theorem rev_sq (d : D) : R.rev (R.rev d) = d := R.rev_rev d
theorem rev_ne (d : D) : R.rev d ≠ d := fun h => R.vertex_rev_ne d (congrArg R.vertex h)

@[simp] theorem vertex_prev (d : D) : R.vertex (R.next.symm d) = R.vertex d := by
  have h := R.vertex_next (R.next.symm d)
  simpa using h.symm

@[simp] theorem edge_rev (d : D) : R.edge (R.rev d) = R.edge d :=
  (R.edge_fibre d _).2 (.inr rfl)

theorem next_ne (d : D) : R.next d ≠ d := by
  obtain ⟨i, hi⟩ := ((R.vertex_cycle (R.vertex d)).cover d).1 rfl
  intro h
  have hs := (R.vertex_cycle (R.vertex d)).succ i
  have heq : (R.vertex_cycle (R.vertex d)).pos i = (R.vertex_cycle (R.vertex d)).pos (i + 1) := by
    calc
      _ = d := hi
      _ = R.next d := h.symm
      _ = R.next ((R.vertex_cycle (R.vertex d)).pos i) := congrArg R.next hi.symm
      _ = _ := hs
  have he := (R.vertex_cycle (R.vertex d)).inj heq
  have hi' : i ≠ i+1 := by
    intro h
    have := congrArg Fin.val h
    rw [Fin.val_add,Fin.val_one] at this
    have hik := i.isLt
    by_cases hlt : i.val+1 < (R.vertex_cycle (R.vertex d)).n+2
    · rw [Nat.mod_eq_of_lt hlt] at this
      omega
    · have hh : i.val+1=(R.vertex_cycle (R.vertex d)).n+2 := by omega
      rw [hh,Nat.mod_self] at this
      omega
  exact hi' he

theorem prev_ne (d : D) : R.next.symm d ≠ d := by
  intro h
  apply R.next_ne d
  simpa using (congrArg R.next h).symm

theorem prev_ne_rev (d : D) : R.next.symm d ≠ R.rev d := by
  intro h
  exact R.vertex_rev_ne d (by rw [← h, R.vertex_prev])

theorem next_ne_rev (d : D) : R.next d ≠ R.rev d := by
  intro h
  exact R.vertex_rev_ne d (by rw [← h, R.vertex_next])

@[simp] theorem face_rev_prev (d : D) : R.face (R.rev (R.next.symm d)) = R.face d := by
  have h := R.face_next_rev (R.rev (R.next.symm d))
  simpa using h.symm

/-- Centers of vertex disks, edge strips, face disks, and the two ports for each dart. -/
inductive Point (D V E F : Type*) where
| vertex : V → Point D V E F
| edge : E → Point D V E F
| face : F → Point D V E F
| l : D → Point D V E F
| r : D → Point D V E F
deriving DecidableEq, Fintype

local notation "W" => Point D V E F
local notation "v" => Point.vertex (D:=D) (E:=E) (F:=F)
local notation "e" => Point.edge (D:=D) (V:=V) (F:=F)
local notation "f" => Point.face (D:=D) (V:=V) (E:=E)
local notation "L" => Point.l (V:=V) (E:=E) (F:=F)
local notation "A" => Point.r (V:=V) (E:=E) (F:=F)

/-- Each triangle is indexed by a dart and one of six roles. The triples are coherently oriented. -/
def triple (k : Fin 6) (d : D) : W × W × W :=
  match k.val with
  | 0 => (v (R.vertex d), L d, A d)
  | 1 => (v (R.vertex d), A d, L (R.next d))
  | 2 => (e (R.edge d), A d, L d)
  | 3 => (e (R.edge d), L d, A (R.rev d))
  | 4 => (f (R.face d), A (R.rev d), L d)
  | _ => (f (R.face d), L (R.next (R.rev d)), A (R.rev d))

def triangle (k : Fin 6) (d : D) : Finset W :=
  let (a,b,c) := R.triple k d
  {a,b,c}

def surface : PreAbstractSimplicialComplex W :=
  TopComb.Nerve.generated {s | ∃ k : Fin 6, ∃ d, s = R.triangle k d}

theorem mem_surface (s : Finset W) :
    s ∈ R.surface ↔ s.Nonempty ∧ ∃ k : Fin 6, ∃ d, s ⊆ R.triangle k d := by
  change (_ ∧ ∃ q ∈ {s | ∃ k : Fin 6, ∃ d, s = R.triangle k d}, s ⊆ q) ↔ _
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hs, q, ⟨k, d, rfl⟩, h⟩
    exact ⟨hs,k,d,h⟩
  · rintro ⟨hs,k,d,h⟩
    exact ⟨hs,R.triangle k d,⟨k,d,rfl⟩,h⟩

theorem triangle_mem (k : Fin 6) (d : D) : R.triangle k d ∈ R.surface := by
  apply (R.mem_surface _).2
  refine ⟨?_,k,d,subset_rfl⟩
  fin_cases k <;> simp [triangle,triple]

theorem card_triangle (k : Fin 6) (d : D) : (R.triangle k d).card = 3 := by
  fin_cases k <;> simp [triangle,triple, Finset.card_insert_of_notMem]

/-- Link membership reduces to triangle incidence after deleting its chosen vertex. -/
theorem link_iff (x : W) (s : Finset W) :
    s ∈ link R.surface {x} ↔ s.Nonempty ∧ ∃ k : Fin 6, ∃ d,
      x ∈ R.triangle k d ∧ s ⊆ (R.triangle k d).erase x := by
  constructor
  · intro h
    have hs : s.Nonempty := (link R.surface {x}).isRelLowerSet_faces h |>.1
    obtain ⟨hn, hm⟩ := (mem_link_singleton hs).1 h
    obtain ⟨-,k,d,ht⟩ := (R.mem_surface _).1 hm
    exact ⟨hs,k,d,ht (Finset.mem_insert_self _ _),fun y hy =>
      Finset.mem_erase.2 ⟨fun he => hn (he ▸ hy),ht (Finset.mem_insert_of_mem hy)⟩⟩
  · rintro ⟨hs,k,d,hx,ht⟩
    apply (mem_link_singleton hs).2
    refine ⟨fun hx' => (Finset.notMem_erase _ _) (ht hx'),(R.mem_surface _).2 ?_⟩
    exact ⟨by simp,k,d,fun y hy => (Finset.mem_insert.1 hy).elim
      (fun h => h.symm ▸ hx) (fun hy => Finset.mem_of_mem_erase (ht hy))⟩

theorem link_vertex_iff (x : V) (s : Finset W) :
    s ∈ link R.surface {v x} ↔ s.Nonempty ∧ ∃ d, R.vertex d = x ∧
      (s ⊆ {L d,A d} ∨ s ⊆ {A d,L (R.next d)}) := by
  rw [R.link_iff]
  constructor
  · rintro ⟨hs,k,d,hx,ht⟩
    fin_cases k
    · simp [triangle,triple] at hx
      subst x
      exact ⟨hs,d,rfl,Or.inl (by simpa [triangle,triple] using ht)⟩
    · simp [triangle,triple] at hx
      subst x
      exact ⟨hs,d,rfl,Or.inr (by simpa [triangle,triple] using ht)⟩
    · simp [triangle,triple] at hx
    · simp [triangle,triple] at hx
    · simp [triangle,triple] at hx
    · simp [triangle,triple] at hx
  · rintro ⟨hs,d,hd,ht|ht⟩
    · subst x
      exact ⟨hs,0,d,by simp [triangle,triple],by simpa [triangle,triple] using ht⟩
    · subst x
      exact ⟨hs,1,d,by simp [triangle,triple],by simpa [triangle,triple] using ht⟩

theorem link_edge_iff (x : E) (s : Finset W) :
    s ∈ link R.surface {e x} ↔ s.Nonempty ∧ ∃ d, R.edge d = x ∧
      (s ⊆ {L d,A d} ∨ s ⊆ {A d,L (R.rev d)}) := by
  rw [R.link_iff]
  constructor
  · rintro ⟨hs,k,d,hx,ht⟩
    fin_cases k
    · simp [triangle,triple] at hx
    · simp [triangle,triple] at hx
    · simp [triangle,triple] at hx
      subst x
      exact ⟨hs,d,rfl,Or.inl (by simpa [triangle,triple,Finset.pair_comm,Finset.erase_insert_of_ne] using ht)⟩
    · simp [triangle,triple] at hx
      subst x
      exact ⟨hs,R.rev d,R.edge_rev d,Or.inr
        (by simpa [triangle,triple,Finset.pair_comm,Finset.erase_insert_of_ne] using ht)⟩
    · simp [triangle,triple] at hx
    · simp [triangle,triple] at hx
  · rintro ⟨hs,d,hd,ht|ht⟩
    · subst x
      exact ⟨hs,2,d,by simp [triangle,triple],by simpa [triangle,triple,Finset.pair_comm,Finset.erase_insert_of_ne] using ht⟩
    · subst x
      exact ⟨hs,3,R.rev d,by simp [triangle,triple],
        by simpa [triangle,triple,Finset.pair_comm,Finset.erase_insert_of_ne] using ht⟩

theorem link_face_iff (x : F) (s : Finset W) :
    s ∈ link R.surface {f x} ↔ s.Nonempty ∧ ∃ d, R.face d = x ∧
      (s ⊆ {L d,A (R.rev d)} ∨ s ⊆ {A (R.rev d),L (R.next (R.rev d))}) := by
  rw [R.link_iff]
  constructor
  · rintro ⟨hs,k,d,hx,ht⟩
    fin_cases k
    · simp [triangle,triple] at hx
    · simp [triangle,triple] at hx
    · simp [triangle,triple] at hx
    · simp [triangle,triple] at hx
    · simp [triangle,triple] at hx
      subst x
      exact ⟨hs,d,rfl,Or.inl (by simpa [triangle,triple,Finset.pair_comm,Finset.erase_insert_of_ne] using ht)⟩
    · simp [triangle,triple] at hx
      subst x
      exact ⟨hs,d,rfl,Or.inr (by simpa [triangle,triple,Finset.pair_comm,Finset.erase_insert_of_ne] using ht)⟩
  · rintro ⟨hs,d,hd,ht|ht⟩
    · subst x
      exact ⟨hs,4,d,by simp [triangle,triple],by simpa [triangle,triple,Finset.pair_comm,Finset.erase_insert_of_ne] using ht⟩
    · subst x
      exact ⟨hs,5,d,by simp [triangle,triple],by simpa [triangle,triple,Finset.pair_comm,Finset.erase_insert_of_ne] using ht⟩

theorem vertex_link_cycle (x : V) : IsCycleComplex (link R.surface {v x}) := by
  let c := R.vertex_cycle x
  apply alternating_cycle (fun i => L (c.pos i)) (fun i => A (c.pos i))
    (fun i j h => c.inj (Point.l.inj h)) (fun i j h => c.inj (Point.r.inj h)) (by simp)
  intro s
  rw [R.link_vertex_iff]
  constructor
  · rintro ⟨hs,d,hd,ht⟩
    obtain ⟨i,rfl⟩ := (c.cover d).1 hd
    exact ⟨hs,i,by simpa only [c.succ] using ht⟩
  · rintro ⟨hs,i,ht⟩
    exact ⟨hs,c.pos i,(c.cover _).2 ⟨i,rfl⟩,by simpa only [c.succ] using ht⟩

/-- Every edge has a cyclic two-dart fibre. -/
noncomputable def edge_cycle (x : E) : CycleCoordinates R.rev R.edge x := by
  classical
  let d := Classical.choose (R.edge_surj x)
  have hd : R.edge d = x := Classical.choose_spec (R.edge_surj x)
  exact {
    n := 0
    pos := ![d,R.rev d]
    inj := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [R.rev_ne d,Ne.symm (R.rev_ne d)]
    cover := by
      intro a
      rw [← hd,R.edge_fibre]
      constructor
      · rintro (rfl|rfl)
        · exact ⟨0,rfl⟩
        · exact ⟨1,rfl⟩
      · rintro ⟨i,rfl⟩
        fin_cases i <;> simp
    succ := by intro i; fin_cases i <;> simp
  }

theorem edge_link_cycle (x : E) : IsCycleComplex (link R.surface {e x}) := by
  let c := R.edge_cycle x
  apply alternating_cycle (fun i => L (c.pos i)) (fun i => A (c.pos i))
    (fun i j h => c.inj (Point.l.inj h)) (fun i j h => c.inj (Point.r.inj h)) (by simp)
  intro s
  rw [R.link_edge_iff]
  constructor
  · rintro ⟨hs,d,hd,ht⟩
    obtain ⟨i,rfl⟩ := (c.cover d).1 hd
    exact ⟨hs,i,by simpa only [c.succ] using ht⟩
  · rintro ⟨hs,i,ht⟩
    exact ⟨hs,c.pos i,(c.cover _).2 ⟨i,rfl⟩,by simpa only [c.succ] using ht⟩

theorem face_link_cycle (x : F) : IsCycleComplex (link R.surface {f x}) := by
  let c := R.face_cycle x
  apply alternating_cycle (fun i => L (c.pos i)) (fun i => A (R.rev (c.pos i)))
    (fun i j h => c.inj (Point.l.inj h)) (fun i j h => c.inj (R.rev.injective (Point.r.inj h))) (by simp)
  intro s
  rw [R.link_face_iff]
  constructor
  · rintro ⟨hs,d,hd,ht⟩
    obtain ⟨i,rfl⟩ := (c.cover d).1 hd
    have hh := c.succ i
    change R.next (R.rev (c.pos i)) = c.pos (i+1) at hh
    exact ⟨hs,i,by simpa only [hh] using ht⟩
  · rintro ⟨hs,i,ht⟩
    have hh := c.succ i
    change R.next (R.rev (c.pos i)) = c.pos (i+1) at hh
    exact ⟨hs,c.pos i,(c.cover _).2 ⟨i,rfl⟩,by simpa only [hh] using ht⟩

theorem link_left_iff (d : D) (s : Finset W) :
    s ∈ link R.surface {L d} ↔ s.Nonempty ∧
      (s ⊆ {v (R.vertex d),A d} ∨
       s ⊆ {A d,e (R.edge d)} ∨
       s ⊆ {e (R.edge d),A (R.rev d)} ∨
       s ⊆ {A (R.rev d),f (R.face d)} ∨
       s ⊆ {f (R.face d),A (R.next.symm d)} ∨
       s ⊆ {A (R.next.symm d),v (R.vertex d)}) := by
  rw [R.link_iff]
  constructor
  · rintro ⟨hs,k,a,hx,ht⟩
    fin_cases k
    · simp [triangle,triple] at hx
      subst a
      exact ⟨hs,Or.inl (by simpa [triangle,triple,Finset.pair_comm,Finset.erase_insert_of_ne] using ht)⟩
    · simp [triangle,triple] at hx
      have ha : a = R.next.symm d := by
        apply R.next.injective
        simpa using hx.symm
      subst a
      exact ⟨hs,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simpa [triangle,triple,Finset.pair_comm,Finset.erase_insert_of_ne] using ht)))))⟩
    · simp [triangle,triple] at hx
      subst a
      exact ⟨hs,Or.inr (Or.inl (by simpa [triangle,triple,Finset.pair_comm,Finset.erase_insert_of_ne] using ht))⟩
    · simp [triangle,triple] at hx
      subst a
      exact ⟨hs,Or.inr (Or.inr (Or.inl (by simpa [triangle,triple,Finset.pair_comm,Finset.erase_insert_of_ne] using ht)))⟩
    · simp [triangle,triple] at hx
      subst a
      exact ⟨hs,Or.inr (Or.inr (Or.inr (Or.inl (by simpa [triangle,triple,Finset.pair_comm,Finset.erase_insert_of_ne] using ht))))⟩
    · simp [triangle,triple] at hx
      have ha : a = R.rev (R.next.symm d) := by
        apply R.rev.injective
        apply R.next.injective
        simpa using hx.symm
      subst a
      exact ⟨hs,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simpa [triangle,triple,Finset.pair_comm,Finset.erase_insert_of_ne] using ht)))))⟩
  · rintro ⟨hs,ht|ht|ht|ht|ht|ht⟩
    · exact ⟨hs,0,d,by simp [triangle,triple],
        by simpa [triangle,triple,Finset.pair_comm,Finset.erase_insert_of_ne] using ht⟩
    · exact ⟨hs,2,d,by simp [triangle,triple],
        by simpa [triangle,triple,Finset.pair_comm,Finset.erase_insert_of_ne] using ht⟩
    · exact ⟨hs,3,d,by simp [triangle,triple],
        by simpa [triangle,triple,Finset.pair_comm,Finset.erase_insert_of_ne] using ht⟩
    · exact ⟨hs,4,d,by simp [triangle,triple],
        by simpa [triangle,triple,Finset.pair_comm,Finset.erase_insert_of_ne] using ht⟩
    · exact ⟨hs,5,R.rev (R.next.symm d),by simp [triangle,triple],
        by simpa [triangle,triple,Finset.pair_comm,Finset.erase_insert_of_ne] using ht⟩
    · exact ⟨hs,1,R.next.symm d,by simp [triangle,triple],
        by simpa [triangle,triple,Finset.pair_comm,Finset.erase_insert_of_ne] using ht⟩

theorem left_link_cycle (d : D) : IsCycleComplex (link R.surface {L d}) := by
  let c : Fin (3+3) → W := ![v (R.vertex d),A d,e (R.edge d),A (R.rev d),f (R.face d),A (R.next.symm d)]
  refine ⟨3,c,?_,?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [c,R.rev_ne d,Ne.symm (R.rev_ne d),
      R.prev_ne d,Ne.symm (R.prev_ne d),R.prev_ne_rev d,Ne.symm (R.prev_ne_rev d),
      R.next_ne d,Ne.symm (R.next_ne d),R.next_ne_rev d,Ne.symm (R.next_ne_rev d)]
  · intro s
    rw [R.link_left_iff]
    constructor
    · rintro ⟨hs,ht|ht|ht|ht|ht|ht⟩
      · exact ⟨hs,0,by simpa [c] using ht⟩
      · exact ⟨hs,1,by simpa [c] using ht⟩
      · exact ⟨hs,2,by simpa [c] using ht⟩
      · exact ⟨hs,3,by simpa [c] using ht⟩
      · exact ⟨hs,4,by simpa [c] using ht⟩
      · exact ⟨hs,5,by simpa [c] using ht⟩
    · rintro ⟨hs,i,ht⟩
      fin_cases i
      · exact ⟨hs,Or.inl (by simpa [c] using ht)⟩
      · exact ⟨hs,Or.inr (Or.inl (by simpa [c] using ht))⟩
      · exact ⟨hs,Or.inr (Or.inr (Or.inl (by simpa [c] using ht)))⟩
      · exact ⟨hs,Or.inr (Or.inr (Or.inr (Or.inl (by simpa [c] using ht))))⟩
      · exact ⟨hs,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simpa [c] using ht)))))⟩
      · exact ⟨hs,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simpa [c] using ht)))))⟩

theorem link_right_iff (d : D) (s : Finset W) :
    s ∈ link R.surface {A d} ↔ s.Nonempty ∧
      (s ⊆ {v (R.vertex d),L d} ∨
       s ⊆ {L d,e (R.edge d)} ∨
       s ⊆ {e (R.edge d),L (R.rev d)} ∨
       s ⊆ {L (R.rev d),f (R.face (R.rev d))} ∨
       s ⊆ {f (R.face (R.rev d)),L (R.next d)} ∨
       s ⊆ {L (R.next d),v (R.vertex d)}) := by
  rw [R.link_iff]
  constructor
  · rintro ⟨hs,k,a,hx,ht⟩
    fin_cases k
    · simp [triangle,triple] at hx
      subst a
      exact ⟨hs,Or.inl (by simpa [triangle,triple,Finset.pair_comm,Finset.erase_insert_of_ne] using ht)⟩
    · simp [triangle,triple] at hx
      subst a
      exact ⟨hs,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simpa [triangle,triple,Finset.pair_comm,Finset.erase_insert_of_ne] using ht)))))⟩
    · simp [triangle,triple] at hx
      subst a
      exact ⟨hs,Or.inr (Or.inl (by simpa [triangle,triple,Finset.pair_comm,Finset.erase_insert_of_ne] using ht))⟩
    · simp [triangle,triple] at hx
      have ha : a = R.rev d := by
        apply R.rev.injective
        simpa using hx.symm
      subst a
      exact ⟨hs,Or.inr (Or.inr (Or.inl (by simpa [triangle,triple,Finset.pair_comm,Finset.erase_insert_of_ne] using ht)))⟩
    · simp [triangle,triple] at hx
      have ha : a = R.rev d := by
        apply R.rev.injective
        simpa using hx.symm
      subst a
      exact ⟨hs,Or.inr (Or.inr (Or.inr (Or.inl (by simpa [triangle,triple,Finset.pair_comm,Finset.erase_insert_of_ne] using ht))))⟩
    · simp [triangle,triple] at hx
      have ha : a = R.rev d := by
        apply R.rev.injective
        simpa using hx.symm
      subst a
      exact ⟨hs,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simpa [triangle,triple,Finset.pair_comm,Finset.erase_insert_of_ne] using ht)))))⟩
  · rintro ⟨hs,ht|ht|ht|ht|ht|ht⟩
    · exact ⟨hs,0,d,by simp [triangle,triple],
        by simpa [triangle,triple,Finset.pair_comm,Finset.erase_insert_of_ne] using ht⟩
    · exact ⟨hs,2,d,by simp [triangle,triple],
        by simpa [triangle,triple,Finset.pair_comm,Finset.erase_insert_of_ne] using ht⟩
    · exact ⟨hs,3,R.rev d,by simp [triangle,triple],
        by simpa [triangle,triple,Finset.pair_comm,Finset.erase_insert_of_ne] using ht⟩
    · exact ⟨hs,4,R.rev d,by simp [triangle,triple],
        by simpa [triangle,triple,Finset.pair_comm,Finset.erase_insert_of_ne] using ht⟩
    · exact ⟨hs,5,R.rev d,by simp [triangle,triple],
        by simpa [triangle,triple,Finset.pair_comm,Finset.erase_insert_of_ne] using ht⟩
    · exact ⟨hs,1,d,by simp [triangle,triple],
        by simpa [triangle,triple,Finset.pair_comm,Finset.erase_insert_of_ne] using ht⟩

theorem right_link_cycle (d : D) : IsCycleComplex (link R.surface {A d}) := by
  let c : Fin (3+3) → W := ![v (R.vertex d),L d,e (R.edge d),L (R.rev d),f (R.face (R.rev d)),L (R.next d)]
  refine ⟨3,c,?_,?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [c,R.rev_ne d,Ne.symm (R.rev_ne d),
      R.prev_ne d,Ne.symm (R.prev_ne d),R.prev_ne_rev d,Ne.symm (R.prev_ne_rev d),
      R.next_ne d,Ne.symm (R.next_ne d),R.next_ne_rev d,Ne.symm (R.next_ne_rev d)]
  · intro s
    rw [R.link_right_iff]
    constructor
    · rintro ⟨hs,ht|ht|ht|ht|ht|ht⟩
      · exact ⟨hs,0,by simpa [c] using ht⟩
      · exact ⟨hs,1,by simpa [c] using ht⟩
      · exact ⟨hs,2,by simpa [c] using ht⟩
      · exact ⟨hs,3,by simpa [c] using ht⟩
      · exact ⟨hs,4,by simpa [c] using ht⟩
      · exact ⟨hs,5,by simpa [c] using ht⟩
    · rintro ⟨hs,i,ht⟩
      fin_cases i
      · exact ⟨hs,Or.inl (by simpa [c] using ht)⟩
      · exact ⟨hs,Or.inr (Or.inl (by simpa [c] using ht))⟩
      · exact ⟨hs,Or.inr (Or.inr (Or.inl (by simpa [c] using ht)))⟩
      · exact ⟨hs,Or.inr (Or.inr (Or.inr (Or.inl (by simpa [c] using ht))))⟩
      · exact ⟨hs,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simpa [c] using ht)))))⟩
      · exact ⟨hs,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simpa [c] using ht)))))⟩

variable [Fintype D] [Fintype V] [Fintype E] [Fintype F]

/-- The ribbon construction is a triangulated closed surface, including all six types of links. -/
theorem isTriangulatedSurface : IsTriangulatedSurface R.surface := by
  constructor
  · exact Set.toFinite _
  · intro x hx
    cases x with
    | vertex x => exact R.vertex_link_cycle x
    | edge x => exact R.edge_link_cycle x
    | face x => exact R.face_link_cycle x
    | l x => exact R.left_link_cycle x
    | r x => exact R.right_link_cycle x


/-- The three tags of a triangle uniquely determine its dart and role. -/
def triangleCenter (k : Fin 6) (d : D) : W := (R.triple k d).1

def triangleLeft (k : Fin 6) (d : D) : D :=
  match k.val with
  | 1 => R.next d
  | 5 => R.next (R.rev d)
  | _ => d

def triangleRight (k : Fin 6) (d : D) : D :=
  if k.val < 3 then d else R.rev d

theorem triangle_tags (k : Fin 6) (d : D) :
    R.triangle k d = {R.triangleCenter k d,L (R.triangleLeft k d),A (R.triangleRight k d)} := by
  fin_cases k <;> simp [triangle,triple,triangleCenter,triangleLeft,triangleRight,Finset.pair_comm]

theorem triangle_injective : Function.Injective (fun p : Fin 6 × D => R.triangle p.1 p.2) := by
  rintro ⟨k,d⟩ ⟨j,b⟩ h
  change R.triangle k d = R.triangle j b at h
  have hC : R.triangleCenter k d ∈ R.triangle j b := h ▸ (by rw [R.triangle_tags]; simp)
  have hL : L (R.triangleLeft k d) ∈ R.triangle j b := h ▸ (by rw [R.triangle_tags]; simp)
  have hA : A (R.triangleRight k d) ∈ R.triangle j b := h ▸ (by rw [R.triangle_tags]; simp)
  fin_cases k <;> fin_cases j <;>
    simp [triangleCenter,triangleLeft,triangleRight,triangle,triple] at hC hL hA ⊢ <;>
    try (subst b; first | rfl | exact False.elim (R.next_ne d hL) | exact False.elim (R.next_ne d hL.symm) | exact False.elim (R.rev_ne d hA) | exact False.elim (R.rev_ne d hA.symm))
  · exact R.next_ne d (hL.trans hA.symm)
  · apply R.next_ne_rev (R.rev b)
    simpa using hL.symm.trans hA
  · apply R.next_ne_rev (R.rev d)
    simpa using hL.trans hA.symm

theorem singleton_mem_surface (x : W) : ({x} : Finset W) ∈ R.surface := by
  cases x with
  | vertex x =>
    let c := R.vertex_cycle x
    exact (R.mem_surface _).2 ⟨by simp,0,c.pos 0,
      Finset.singleton_subset_iff.2 (by have h := (c.cover _).2 ⟨0,rfl⟩; simp [triangle,triple,h])⟩
  | edge x =>
    obtain ⟨d,rfl⟩ := R.edge_surj x
    exact (R.mem_surface _).2 ⟨by simp,2,d,by simp [triangle,triple,Finset.insert_subset_iff]⟩
  | face x =>
    let c := R.face_cycle x
    exact (R.mem_surface _).2 ⟨by simp,4,c.pos 0,
      Finset.singleton_subset_iff.2 (by have h := (c.cover _).2 ⟨0,rfl⟩; simp [triangle,triple,h])⟩
  | l d => exact (R.mem_surface _).2 ⟨by simp,0,d,by simp [triangle,triple,Finset.insert_subset_iff]⟩
  | r d => exact (R.mem_surface _).2 ⟨by simp,0,d,by simp [triangle,triple,Finset.insert_subset_iff]⟩

theorem faceCount_zero : R.surface.faceCount 0 = Fintype.card W := by
  classical
  rw [faceCount_def]
  let S : Set (Finset W) := {s | s ∈ R.surface ∧ s.card = 0+1}
  change S.ncard = _
  have hS : S = (fun x : W => ({x} : Finset W)) '' (Set.univ : Set W) := by
    ext s
    simp only [S,Set.mem_ofPred_eq,Set.mem_image,Set.mem_univ,true_and,Nat.zero_add]
    constructor
    · rintro ⟨hs,hcard⟩
      obtain ⟨x,rfl⟩ := Finset.card_eq_one.1 hcard
      exact ⟨x,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨R.singleton_mem_surface x,by simp⟩
  rw [hS,Set.ncard_image_of_injective _ Finset.singleton_injective]
  simp

theorem faceCount_two : R.surface.faceCount 2 = 6 * Fintype.card D := by
  classical
  rw [faceCount_def]
  let S : Set (Finset W) := {s | s ∈ R.surface ∧ s.card = 2+1}
  change S.ncard = _
  have hS : S = (fun p : Fin 6 × D => R.triangle p.1 p.2) '' Set.univ := by
    ext s
    simp only [S,Set.mem_ofPred_eq,Set.mem_image,Set.mem_univ,true_and]
    constructor
    · rintro ⟨hs,hcard⟩
      obtain ⟨-,k,d,hsub⟩ := (R.mem_surface s).1 hs
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [R.card_triangle,hcard])
      exact ⟨(k,d),heq.symm⟩
    · rintro ⟨⟨k,d⟩,rfl⟩
      exact ⟨R.triangle_mem k d,R.card_triangle k d⟩
  rw [hS,Set.ncard_image_of_injective _ R.triangle_injective]
  simp

/-- A direct count of the five disjoint families of vertices. -/
theorem card_point :
    Fintype.card W = Fintype.card V + Fintype.card E + Fintype.card F + 2*Fintype.card D := by
  let q : W ≃ V ⊕ E ⊕ F ⊕ D ⊕ D := {
    toFun := fun x => match x with
      | .vertex x => .inl x
      | .edge x => .inr (.inl x)
      | .face x => .inr (.inr (.inl x))
      | .l d => .inr (.inr (.inr (.inl d)))
      | .r d => .inr (.inr (.inr (.inr d)))
    invFun := fun x => match x with
      | .inl x => .vertex x
      | .inr (.inl x) => .edge x
      | .inr (.inr (.inl x)) => .face x
      | .inr (.inr (.inr (.inl d))) => .l d
      | .inr (.inr (.inr (.inr d))) => .r d
    left_inv := by intro x; cases x <;> rfl
    right_inv := by rintro (x1|x2|x3|x4|x5) <;> rfl
  }
  rw [Fintype.card_congr q]
  simp
  omega

/-- The Euler characteristic of the capped ribbon surface. -/
theorem eulerChar_ribbon :
    R.surface.eulerChar = (Fintype.card V : Int) + Fintype.card E + Fintype.card F - Fintype.card D := by
  have h := R.isTriangulatedSurface.faceCount_two_eq
  rw [R.faceCount_zero,card_point,R.faceCount_two] at h
  push_cast at h
  omega


/-- The underlying graph connects two original vertices through their paired ports and edge
center. -/
theorem graph_edge_path (d : D) :
    Relation.ReflTransGen (fun a b : W => ({a,b} : Finset W) ∈ R.surface)
      (v (R.vertex d)) (v (R.vertex (R.rev d))) := by
  have h1 : ({v (R.vertex d),L d} : Finset W) ∈ R.surface :=
    (R.mem_surface _).2 ⟨by simp,0,d,by simp [triangle,triple,Finset.insert_subset_iff]⟩
  have h2 : ({L d,e (R.edge d)} : Finset W) ∈ R.surface :=
    (R.mem_surface _).2 ⟨by simp,2,d,by simp [triangle,triple,Finset.insert_subset_iff]⟩
  have h3 : ({e (R.edge d),L (R.rev d)} : Finset W) ∈ R.surface :=
    (R.mem_surface _).2 ⟨by simp,2,R.rev d,by simp [triangle,triple,Finset.insert_subset_iff]⟩
  have h4 : ({L (R.rev d),v (R.vertex (R.rev d))} : Finset W) ∈ R.surface :=
    (R.mem_surface _).2 ⟨by simp,0,R.rev d,by simp [triangle,triple,Finset.insert_subset_iff]⟩
  have hp : Relation.ReflTransGen (fun a b : W => ({a,b} : Finset W) ∈ R.surface)
      (v (R.vertex d)) (L d) := .single h1
  exact ((hp.tail h2).tail h3).tail h4

theorem to_vertex_path (x : W) :
    ∃ y : V, Relation.ReflTransGen (fun a b : W => ({a,b} : Finset W) ∈ R.surface) x (v y) := by
  cases x with
  | vertex x => exact ⟨x,.refl⟩
  | edge x =>
    obtain ⟨d,rfl⟩ := R.edge_surj x
    refine ⟨R.vertex d,Relation.ReflTransGen.tail (b := L d) (Relation.ReflTransGen.single ?_) ?_⟩
    · exact (R.mem_surface _).2 ⟨by simp,2,d,by simp [triangle,triple,Finset.insert_subset_iff]⟩
    · exact (R.mem_surface _).2 ⟨by simp,0,d,by simp [triangle,triple,Finset.insert_subset_iff]⟩
  | face x =>
    let c := R.face_cycle x
    let d := c.pos 0
    have hd : R.face d=x := (c.cover _).2 ⟨0,rfl⟩
    refine ⟨R.vertex d,Relation.ReflTransGen.tail (b := L d) (Relation.ReflTransGen.single ?_) ?_⟩
    · exact (R.mem_surface _).2 ⟨by simp,4,d,by simp [triangle,triple,hd,Finset.insert_subset_iff]⟩
    · exact (R.mem_surface _).2 ⟨by simp,0,d,by simp [triangle,triple,Finset.insert_subset_iff]⟩
  | l d => exact ⟨R.vertex d,.single ((R.mem_surface _).2 ⟨by simp,0,d,by simp [triangle,triple,Finset.insert_subset_iff]⟩)⟩
  | r d => exact ⟨R.vertex d,.single ((R.mem_surface _).2 ⟨by simp,0,d,by simp [triangle,triple,Finset.insert_subset_iff]⟩)⟩

theorem connected_of_ribbon_connected [Nonempty V]
    (h : ∀ x y : V, Relation.ReflTransGen
      (fun a b => ∃ d, R.vertex d=a ∧ R.vertex (R.rev d)=b) x y) :
    IsConnectedComplex R.surface := by
  have hvertex : ∀ a b : V,
      Relation.ReflTransGen (fun x y : W => ({x,y} : Finset W) ∈ R.surface) (v a) (v b) := by
    intro a b
    induction h a b with
    | refl => exact .refl
    | tail hab hbc ih =>
      obtain ⟨d,hd,hd'⟩ := hbc
      exact ih.trans (hd ▸ hd' ▸ R.graph_edge_path d)
  have hsymm : Std.Symm (fun x y : W => ({x,y} : Finset W) ∈ R.surface) :=
    ⟨fun x y hxy => by rwa [Finset.pair_comm]⟩
  refine ⟨⟨v (Classical.choice inferInstance),R.singleton_mem_surface _⟩,?_⟩
  intro x y hx hy
  obtain ⟨a,ha⟩ := R.to_vertex_path x
  obtain ⟨b,hb⟩ := R.to_vertex_path y
  exact (ha.trans (hvertex a b)).trans (Std.Symm.symm _ _ hb)


/-- A cyclic reindexing of an oriented triangle. -/
def cyclicTriple (k : Fin 6) (j : Fin 3) (d : D) : W × W × W :=
  let (a,b,c) := R.triple k d
  match j.val with
  | 0 => (a,b,c)
  | 1 => (b,c,a)
  | _ => (c,a,b)

def directedPair (k : Fin 6) (j : Fin 3) (d : D) : W × W :=
  ((R.cyclicTriple k j d).1,(R.cyclicTriple k j d).2.1)

theorem directedPair_injective :
    Function.Injective (fun p : Fin 6 × Fin 3 × D => R.directedPair p.1 p.2.1 p.2.2) := by
  rintro ⟨k,j,d⟩ ⟨k',j',b⟩ h
  change R.directedPair k j d = R.directedPair k' j' b at h
  fin_cases k <;> fin_cases j <;> fin_cases k' <;> fin_cases j' <;>
    simp [directedPair,cyclicTriple,triple] at h ⊢ <;> (try exact h) <;> (try exact h.1) <;> (try exact h.2)
  · exact R.rev_ne b (h.2.symm.trans h.1)
  · exact R.next_ne (R.rev b) (h.1.symm.trans h.2)
  · exact R.next_ne d (h.2.trans h.1.symm)
  · have hh : R.rev d = b := by simpa using congrArg R.rev h.1
    exact R.next_ne_rev d (h.2.trans hh.symm)
  · exact R.next_ne b (h.2.symm.trans h.1)
  · exact R.rev_ne b (h.1.symm.trans h.2)
  · exact R.rev_ne d (h.2.trans h.1.symm)
  · apply R.next_ne_rev (R.rev b)
    simpa using h.1.symm.trans h.2
  · have hh : d=R.rev b := by simpa using congrArg R.rev h.1
    exact R.next_ne_rev b (h.2.symm.trans hh)
  · exact R.rev_ne d (h.1.trans h.2.symm)
  · exact R.next_ne (R.rev d) (h.1.trans h.2.symm)
  · apply R.next_ne_rev (R.rev d)
    simpa using h.1.trans h.2.symm

theorem cyclicTriple_set (k : Fin 6) (j : Fin 3) (d : D) :
    { (R.cyclicTriple k j d).1, (R.cyclicTriple k j d).2.1, (R.cyclicTriple k j d).2.2 } =
      R.triangle k d := by
  rcases h : R.triple k d with ⟨x,y,z⟩
  fin_cases j <;> ext w <;>
    simp [cyclicTriple,triangle,h,or_comm,or_left_comm,or_assoc]

def oriented (a b c : W) : Prop := ∃ k : Fin 6, ∃ j : Fin 3, ∃ d, R.cyclicTriple k j d = (a,b,c)

theorem oriented_triangle {a b c : W} (h : R.oriented a b c) :
    ({a,b,c} : Finset W) ∈ R.surface := by
  obtain ⟨k,j,d,hh⟩ := h
  have hset := R.cyclicTriple_set k j d
  rw [hh] at hset
  simpa [hset] using R.triangle_mem k d

theorem oriented_cycle {a b c : W} (h : R.oriented a b c) : R.oriented b c a := by
  obtain ⟨k,j,d,hh⟩ := h
  rcases ht : R.triple k d with ⟨x,y,z⟩
  fin_cases j
  · refine ⟨k,1,d,?_⟩
    simp [cyclicTriple,ht] at hh ⊢
    tauto
  · refine ⟨k,2,d,?_⟩
    simp [cyclicTriple,ht] at hh ⊢
    tauto
  · refine ⟨k,0,d,?_⟩
    simp [cyclicTriple,ht] at hh ⊢
    tauto

theorem oriented_unique_third {a b c z : W}
    (h1 : R.oriented a b c) (h2 : R.oriented a b z) : c=z := by
  obtain ⟨k,j,d,hh⟩ := h1
  obtain ⟨k',j',d',hh'⟩ := h2
  have hp : R.directedPair k j d = R.directedPair k' j' d' := by
    simp only [directedPair,hh,hh']
  have he : (k,j,d)=(k',j',d') := R.directedPair_injective hp
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl⟩ := he
  rw [hh] at hh'
  exact congrArg (fun p : W × W × W => p.2.2) hh'

theorem oriented_or_opposite {a b c : W} (hK : ({a,b,c} : Finset W) ∈ R.surface)
    (hab : a≠b) (hbc : b≠c) (hac : a≠c) : R.oriented a b c ∨ R.oriented b a c := by
  obtain ⟨-,k,d,hsub⟩ := (R.mem_surface _).1 hK
  have hcard : ({a,b,c} : Finset W).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab,hac]),Finset.card_pair hbc]
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [R.card_triangle,hcard])
  rcases ht : R.triple k d with ⟨x,y,z⟩
  have hset : ({a,b,c} : Finset W) = {x,y,z} := by simpa [triangle,ht] using heq
  have ha : a=x ∨ a=y ∨ a=z := by
    have hm : a∈ ({x,y,z} : Finset W) := hset ▸ Finset.mem_insert_self a _
    simpa using hm
  have hb : b=x ∨ b=y ∨ b=z := by
    have hm : b∈ ({x,y,z} : Finset W) := hset ▸ (by simp)
    simpa using hm
  have hc : c=x ∨ c=y ∨ c=z := by
    have hm : c∈ ({x,y,z} : Finset W) := hset ▸ (by simp)
    simpa using hm
  rcases ha with ha|ha|ha <;> rcases hb with hb|hb|hb <;> rcases hc with hc|hc|hc <;>
    (try exact False.elim (hab (ha.trans hb.symm))) <;>
    (try exact False.elim (hbc (hb.trans hc.symm))) <;>
    (try exact False.elim (hac (ha.trans hc.symm)))
  · exact Or.inl ⟨k,0,d,by simp [cyclicTriple,ht,ha,hb,hc]⟩
  · exact Or.inr ⟨k,2,d,by simp [cyclicTriple,ht,ha,hb,hc]⟩
  · exact Or.inr ⟨k,0,d,by simp [cyclicTriple,ht,ha,hb,hc]⟩
  · exact Or.inl ⟨k,1,d,by simp [cyclicTriple,ht,ha,hb,hc]⟩
  · exact Or.inl ⟨k,2,d,by simp [cyclicTriple,ht,ha,hb,hc]⟩
  · exact Or.inr ⟨k,1,d,by simp [cyclicTriple,ht,ha,hb,hc]⟩

theorem oriented_not_swapped {a b c : W} (hab : a≠b) (hbc : b≠c) (hac : a≠c)
    (h1 : R.oriented a b c) (h2 : R.oriented b a c) : False := by
  obtain ⟨k,j,d,hh⟩ := h1
  obtain ⟨k',j',d',hh'⟩ := h2
  have hs := R.cyclicTriple_set k j d
  have hs' := R.cyclicTriple_set k' j' d'
  rw [hh] at hs
  rw [hh'] at hs'
  have heq : R.triangle k d = R.triangle k' d' := by
    rw [← hs,← hs']
    ext w
    simp [or_comm,or_left_comm,or_assoc]
  have he : (k,d)=(k',d') := R.triangle_injective heq
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,rfl⟩ := he
  rcases ht : R.triple k d with ⟨x,y,z⟩
  fin_cases j <;> fin_cases j' <;>
    simp [cyclicTriple,ht] at hh hh' <;> aesop

/-- The six oriented triangles per dart give a coherent orientation on the entire surface. -/
theorem isOrientable : IsOrientable R.surface := by
  refine ⟨R.oriented,?_⟩
  intro a b c hK hab hbc hac
  have h := R.oriented_or_opposite hK hab hbc hac
  refine ⟨⟨R.oriented_cycle,fun hh => R.oriented_cycle (R.oriented_cycle hh)⟩,?_ ,?_⟩
  · exact ⟨fun h1 h2 => R.oriented_not_swapped hab hbc hac h1 h2,
      fun hn => h.resolve_right hn⟩
  · intro z hZ hza hzb hzc
    have h' := R.oriented_or_opposite hZ hab hzb.symm hza.symm
    constructor
    · intro h1 h2
      exact hzc (R.oriented_unique_third h1 h2).symm
    · intro hn
      by_contra hn'
      exact hzc (R.oriented_unique_third (h.resolve_left hn') (h'.resolve_left hn)).symm


/-- A connected finite ribbon graph realizes an orientable closed surface of the genus
determined by its Euler characteristic. This uses TopComb's actual surface classification. -/
theorem nonempty_homeomorph_orientable_surface [Nonempty V]
    (hc : ∀ x y : V, Relation.ReflTransGen
      (fun a b => ∃ d, R.vertex d=a ∧ R.vertex (R.rev d)=b) x y)
    (g : Nat) (he : R.surface.eulerChar = 2-2*(g:Int)) :
    Nonempty (TopComb.Nerve.Poly R.surface ≃ₜ WordSpace (SurfaceType.orientable g).word) := by
  have hsurf := R.isTriangulatedSurface
  have hconn := R.connected_of_ribbon_connected hc
  obtain ⟨t,⟨q⟩,-⟩ := hsurf.existsUnique_surfaceType hconn
  have ho := (hsurf.isOrientable_iff_surfaceType hconn q).1 R.isOrientable
  have hχ := (hsurf.eulerChar_surfaceType q).trans he
  have ht : t=SurfaceType.orientable g :=
    SurfaceType.ext_of_eulerChar (by simpa [SurfaceType.IsOrientable] using ho) hχ
  subst t
  exact ⟨q⟩

/-- The path representing one dart of the original multigraph in the ribbon triangulation. -/
def dartPath (d : D) : List W :=
  [v (R.vertex d),L d,e (R.edge d),L (R.rev d),v (R.vertex (R.rev d))]

theorem dartPath_nodup (d : D) : (R.dartPath d).Nodup := by
  simp [dartPath,R.rev_ne d,Ne.symm (R.rev_ne d),R.vertex_rev_ne d,Ne.symm (R.vertex_rev_ne d)]

theorem dartPath_rev (d : D) : R.dartPath (R.rev d) = (R.dartPath d).reverse := by
  simp [dartPath]

/-- Two different original edges have no common non-vertex point in their designated
subdivided paths. Parallel edges are permitted. -/
theorem dartPath_intersect {d b : D} (h : R.edge d ≠ R.edge b)
    {x : W} (hd : x ∈ R.dartPath d) (hb : x ∈ R.dartPath b) :
    ∃ a : V, x=v a := by
  cases x with
  | vertex x => exact ⟨x,rfl⟩
  | edge x =>
    simp [dartPath] at hd hb
    exact False.elim (h (hd.symm.trans hb))
  | face x => simp [dartPath] at hd
  | l x =>
    simp [dartPath] at hd hb
    rcases hd with hd | hd <;> rcases hb with hb | hb <;>
      apply False.elim <;> apply h <;>
      first
      | exact congrArg R.edge (hd.symm.trans hb)
      | simpa using congrArg R.edge (hd.symm.trans hb)
  | r x => simp [dartPath] at hd

def dartPathComplex (d : D) : PreAbstractSimplicialComplex W :=
  TopComb.Nerve.generated {s |
      s={v (R.vertex d),L d} ∨ s={L d,e (R.edge d)} ∨
      s={e (R.edge d),L (R.rev d)} ∨ s={L (R.rev d),v (R.vertex (R.rev d))}}

theorem dartPathComplex_le (d : D) : R.dartPathComplex d ≤ R.surface := by
  intro s hs
  obtain ⟨hne,q,hq,hsub⟩ := TopComb.Nerve.mem_generated.1 hs
  have hq' : q ∈ R.surface := by
    change q={v (R.vertex d),L d} ∨ q={L d,e (R.edge d)} ∨
      q={e (R.edge d),L (R.rev d)} ∨ q={L (R.rev d),v (R.vertex (R.rev d))} at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact (R.mem_surface _).2 ⟨by simp,0,d,by simp [triangle,triple,Finset.insert_subset_iff]⟩
    · exact (R.mem_surface _).2 ⟨by simp,2,d,by simp [triangle,triple,Finset.insert_subset_iff]⟩
    · exact (R.mem_surface _).2 ⟨by simp,2,R.rev d,by simp [triangle,triple,Finset.insert_subset_iff]⟩
    · exact (R.mem_surface _).2 ⟨by simp,0,R.rev d,by simp [triangle,triple,Finset.insert_subset_iff]⟩
  exact (R.surface.isRelLowerSet_faces hq').2 hsub hne

def ribbonGraph : PreAbstractSimplicialComplex W := ⨆ d : D, R.dartPathComplex d

theorem ribbonGraph_le : R.ribbonGraph ≤ R.surface :=
  iSup_le R.dartPathComplex_le

/-- The subdivided graph embeds by the usual inclusion of a subcomplex in its realization. -/
noncomputable def graphInclusion :
    C(TopComb.Nerve.Poly R.ribbonGraph,TopComb.Nerve.Poly R.surface) :=
  TopComb.Nerve.polyInclusion R.ribbonGraph_le

theorem graphInclusion_closedEmbedding :
    Topology.IsClosedEmbedding R.graphInclusion := by
  open AbstractSimplicialComplex in
  exact Topology.IsClosedEmbedding.inclusion
    (TopComb.poly_mono (⊤ : AbstractSimplicialComplex W) R.ribbonGraph_le)
    ((TopComb.Nerve.isClosed_poly_top R.ribbonGraph).preimage continuous_subtype_val)

#print axioms isTriangulatedSurface
#print axioms eulerChar_ribbon
#print axioms isOrientable
#print axioms connected_of_ribbon_connected
#print axioms nonempty_homeomorph_orientable_surface
#print axioms graphInclusion_closedEmbedding

end RibbonData

end HananiTutteGenusThree.Ribbon
