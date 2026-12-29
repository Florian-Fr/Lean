module

public import TopComb.Corridor.TwoFacets
public import TopComb.Corridor.Height

/-! # Connectivity and length of the doubled corridor -/

@[expose] public section
noncomputable section
namespace TopComb.Corridor
open Finset SimpleGraph

variable {V : Type} [DecidableEq V] {d m i : ℕ} {B : ℕ → Layer V}

private theorem recolor (D : Layer V) {K : Set (Finset (V × Bool))}
    (h : ∀ f, D.face f false ∈ K) (f : V → Bool) :
    (dual K).Reachable ⟨_,h (fun _ => false)⟩ ⟨_,h f⟩ := by
  let g (s : Finset V) (v : V) := if v ∈ s then f v else false
  have hu (s : Finset V) (hs : s ⊆ D.core) :
      (dual K).Reachable ⟨_,h (fun _ => false)⟩ ⟨_,h (g s)⟩ := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show g ∅ = fun _ => false by ext; simp [g]]
    | @insert x s hx ih =>
      have hc := hs (mem_insert_self ..)
      apply (ih (Subset.trans (subset_insert ..) hs)).trans
      apply reachable
      apply touch_of_subset (a := (x,g s x)) ((D.on_core hc _ _ _).mpr rfl) (by simp)
      rintro ⟨v,b⟩ hv
      obtain ⟨hn,hm⟩ := mem_erase.mp hv
      by_cases he : v = x
      · subst v
        exact (hn (Prod.ext rfl ((D.on_core hc _ _ _).mp hm).symm)).elim
      · simpa [Layer.face,g,he] using hm
  have he : D.face (g D.core) false = D.face f false := by
    have ht : paint D.core (g D.core) = paint D.core f := paint_eq fun v hv => by simp [g,hv]
    rw [Layer.face,Layer.face,ht]
  have eq : (⟨_,h f⟩ : K) = ⟨_,h (g D.core)⟩ := Subtype.ext he.symm
  rw [eq]
  exact hu _ (Subset.refl _)

namespace Chain
variable (h : Chain B d m)
include h

theorem connected : (dual (family B m)).Connected := by
  let K := family B m
  have mem (f) : (B 0).face f false ∈ K := ⟨0,by omega,_,_,rfl⟩
  let U : K := ⟨_,mem (fun _ => false)⟩
  have reach (i : ℕ) (hi : i ≤ m) (A : K) (hA : (B i).Has A.val) :
      (dual K).Reachable U A := by
    induction i generalizing A with
    | zero =>
      obtain ⟨f,c,he⟩ := hA
      have hc : (B 0).face f false = (B 0).face f c := by
        cases c <;> simp [Layer.face,Layer.mate,h.first,insert_comm]
      rw [show A = (⟨_,mem f⟩ : K) from Subtype.ext (hc.trans he).symm]
      exact recolor _ mem f
    | succ i ih =>
      obtain ⟨f,hf⟩ := (B (i+1)).left_sub hA
      rw [← h.link i hi] at hf
      obtain ⟨C,⟨hc,hs⟩,_⟩ := (B i).right_unique f
      let T : K := ⟨C,i,by omega,hc⟩
      refine (ih (by omega) T hc).trans (reachable ?_)
      have ht := h.right_card (show i ≤ m by omega)
      have he : #(paint (B i).right f) + 1 = #C := by
        rw [card_paint,ht,h.card (by omega) hc]
      obtain ⟨x,hx,hxe⟩ := exists_eq_insert_iff.mpr ⟨hs,he⟩
      change Touch C A.val
      apply touch_of_subset (a := x) (by rw [← hxe]; simp)
        ((h.card (by omega) hc).trans (h.card hi hA).symm)
      rwa [← hxe, erase_insert hx]
  have hall (A : K) : (dual K).Reachable U A := by
    obtain ⟨i,hi,ha⟩ := A.property
    exact reach i hi A ha
  have : Nonempty (family B m) := ⟨U⟩
  exact ⟨fun A C => (hall A).symm.trans (hall C)⟩

theorem closed (hv : ∀ v, ∃ i ≤ m, v ∈ (B i).support) : Closed (family B m) d := by
  refine ⟨⟨?_,?_⟩,h.connected,h.two⟩
  · rintro A ⟨i,hi,ha⟩
    exact h.card hi ha
  · rintro ⟨v,c⟩
    obtain ⟨i,hi,hv⟩ := hv v
    let f : V → Bool := fun _ => c
    have mem (b) : (B i).face f b ∈ family B m := ⟨i,hi,f,b,rfl⟩
    rcases mem_insert.mp hv with rfl|hv
    · exact ⟨_,mem c,mem_insert_self ..⟩
    rcases mem_insert.mp hv with rfl|hv
    · exact ⟨_,mem ((B i).mate c),by simp [Layer.face]⟩
    exact ⟨_,mem c,((B i).on_core hv _ _ _).mpr rfl⟩

theorem diameter [Fintype V] : m ≤ (dual (family B m)).diam := by
  have hex (i) (hi : i ≤ m) : ∃ A ∈ family B m, (B i).Has A := by
    have hx : (B i).Has ((B i).face (fun _ => false) false) := ⟨_,_,rfl⟩
    exact ⟨_,⟨i,hi,hx⟩,hx⟩
  refine layers _ h.connected (fun i => (B i).Has) (fun _ h => h) ?_
    (fun i hi j hj _ => h.index_eq hi hj) (hex 0 (by omega)) (hex m le_rfl)
  intro i hi j hj A C ha hc ht
  by_contra! hlt
  have hn : i ≠ j := by omega
  rcases ht with rfl|⟨x,hx,y,_,he⟩
  · exact hn (h.index_eq hi hj ha hc)
  have hh := h.seam hi hj hn ha hc ((card_erase_add_one hx).trans (h.card hi ha))
    (erase_subset ..) (by rw [he]; exact erase_subset ..)
  rcases hh with ⟨h₁,_⟩|⟨h₁,_⟩ <;> omega

end Chain
end TopComb.Corridor
