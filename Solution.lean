module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace Digraph

variable {V W : Type*}

/--
A **tournament** is a directed graph in which every pair of distinct vertices is connected
by exactly one directed edge.
-/
def IsTournament (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u))

/--
An **orientation** of an undirected simple graph `H` is a digraph `D` whose edges
are obtained by directing each edge of `H` in exactly one direction.
-/
def IsOrientation (D : Digraph V) (H : SimpleGraph V) : Prop :=
  (∀ u v, D.Adj u v → H.Adj u v) ∧ (∀ u v, H.Adj u v → (D.Adj u v ↔ ¬ D.Adj v u))

/--
The type of digraph homomorphisms `D →g D'`.
A function `f : V → W` is a digraph homomorphism if `D.Adj u v → D'.Adj (f u) (f v)`.
-/
structure Hom (D : Digraph V) (D' : Digraph W) where
  toFun : V → W
  map_adj' : ∀ {u v : V}, D.Adj u v → D'.Adj (toFun u) (toFun v)

infixl:50 " →g " => Digraph.Hom

instance (D : Digraph V) (D' : Digraph W) : CoeFun (D →g D') (fun _ => V → W) :=
  ⟨Digraph.Hom.toFun⟩

end Digraph

open SimpleGraph Digraph

namespace SumnerUniversalTournamentConjecture

/-- An **oriented tree**: a digraph that is an orientation of a tree. -/
def IsOrientedTree {W : Type*} (D : Digraph W) : Prop :=
  ∃ T : SimpleGraph W, T.IsTree ∧ D.IsOrientation T

/-- The digraph `D` **embeds** in `D'`: there is an injective digraph homomorphism `D →g D'`. -/
def Embeds {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (D : Digraph W) (D' : Digraph V) : Prop :=
  ∃ f : D →g D', Function.Injective f

section Proof

/-- The undirected star graph on `Fin n` centred at `0`. -/
private def starGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u.1 = 0 ∧ v.1 ≠ 0) ∨ (v.1 = 0 ∧ u.1 ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

/-- The out-star digraph on `Fin n` with arcs from `0` to every nonzero vertex. -/
private def outStar (n : ℕ) : Digraph (Fin n) where
  Adj u v := u.1 = 0 ∧ v.1 ≠ 0

private lemma starGraph_connected {n : ℕ} (hn : 2 ≤ n) : (starGraph n).Connected := by
  let c : Fin n := ⟨0, by omega⟩
  have : Nonempty (Fin n) := ⟨c⟩
  have hreach : ∀ v : Fin n, (starGraph n).Reachable c v := fun v => by
    by_cases hv : v.1 = 0
    · have : c = v := Fin.ext hv.symm
      subst this
      exact SimpleGraph.Reachable.refl c
    · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, hv⟩)
  exact ⟨fun u v => (hreach u).symm.trans (hreach v)⟩

private lemma starGraph_isAcyclic {n : ℕ} : (starGraph n).IsAcyclic := by
  intro u p hp
  have hlen : 3 ≤ p.length := hp.three_le_length
  cases p with
  | nil => simp at hlen
  | @cons _ v₁ _ h1 p1 =>
    cases p1 with
    | nil => simp at hlen
    | @cons _ v₂ _ h2 p2 =>
      cases p2 with
      | nil => simp at hlen
      | @cons _ v₃ _ h3 p3 =>
        have hnodup : (v₁ :: v₂ :: p3.support).Nodup := by
          have h := hp.support_nodup
          rwa [Walk.support_cons, Walk.support_cons, Walk.support_cons, List.tail_cons] at h
        have hmem_u_end : u ∈ p3.support := Walk.end_mem_support p3
        have hmem_v3 : v₃ ∈ p3.support := Walk.start_mem_support p3
        rcases h1 with ⟨hu0, hv1ne⟩ | ⟨hv10, hune⟩
        · have hv20 : v₂.1 = 0 := by
            rcases h2 with ⟨h, _⟩ | ⟨h, _⟩
            · exact absurd h hv1ne
            · exact h
          have hv2u : v₂ = u := Fin.ext (by omega)
          rw [List.nodup_cons, List.nodup_cons] at hnodup
          exact hnodup.2.1 (hv2u ▸ hmem_u_end)
        · have hv2ne : v₂.1 ≠ 0 := by
            rcases h2 with ⟨_, h⟩ | ⟨_, h⟩
            · exact h
            · exact absurd hv10 h
          have hv30 : v₃.1 = 0 := by
            rcases h3 with ⟨h, _⟩ | ⟨h, _⟩
            · exact absurd h hv2ne
            · exact h
          have hv13 : v₁ = v₃ := Fin.ext (by omega)
          rw [List.nodup_cons] at hnodup
          exact hnodup.1 (List.mem_cons_of_mem v₂ (hv13 ▸ hmem_v3))

private lemma outStar_isOrientedTree {n : ℕ} (hn : 2 ≤ n) : IsOrientedTree (outStar n) := by
  refine ⟨starGraph n, ⟨starGraph_connected hn, starGraph_isAcyclic⟩, ?_, ?_⟩
  · intro u v h; exact Or.inl h
  · intro u v h
    rcases h with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · constructor
      · intro _ hvu; exact hv hvu.1
      · intro _; exact ⟨hu, hv⟩
    · constructor
      · intro huv; exact absurd huv.1 hu
      · intro hnot; exact absurd ⟨hv, hu⟩ hnot

/-- The regular cyclic tournament on `Fin (2 * n - 3)` where `u → v` iff
`(v - u) mod (2n - 3) ∈ [1, n - 2]`. -/
private def regTournament (n : ℕ) : Digraph (Fin (2 * n - 3)) where
  Adj u v :=
    let m := 2 * n - 3
    1 ≤ (v.1 + m - u.1) % m ∧ (v.1 + m - u.1) % m ≤ n - 2

private lemma regTournament_isTournament {n : ℕ} (hn : 2 ≤ n) :
    (regTournament n).IsTournament := by
  set m := 2 * n - 3
  have hm : 1 ≤ m := by omega
  constructor
  · intro v h
    change 1 ≤ (v.1 + m - v.1) % m ∧ (v.1 + m - v.1) % m ≤ n - 2 at h
    have h0 : (v.1 + m - v.1) % m = 0 := by
      rw [Nat.add_sub_cancel_left]; exact Nat.mod_self m
    omega
  · intro u v huv
    change (1 ≤ (v.1 + m - u.1) % m ∧ (v.1 + m - u.1) % m ≤ n - 2) ↔
      ¬ (1 ≤ (u.1 + m - v.1) % m ∧ (u.1 + m - v.1) % m ≤ n - 2)
    have hne : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
    have hsum : (v.1 + m - u.1) % m + (u.1 + m - v.1) % m = m := by
      have hu := u.2
      have hv := v.2
      by_cases hlt : u.1 < v.1
      · have h1 : (v.1 + m - u.1) % m = v.1 - u.1 := by
          have : v.1 + m - u.1 = (v.1 - u.1) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (u.1 + m - v.1) % m = u.1 + m - v.1 :=
          Nat.mod_eq_of_lt (by omega)
        omega
      · have hgt : v.1 < u.1 := by omega
        have h1 : (v.1 + m - u.1) % m = v.1 + m - u.1 :=
          Nat.mod_eq_of_lt (by omega)
        have h2 : (u.1 + m - v.1) % m = u.1 - v.1 := by
          have : u.1 + m - v.1 = (u.1 - v.1) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    have hpos1 : 1 ≤ (v.1 + m - u.1) % m := by
      by_contra h0
      have hmod0 : (v.1 + m - u.1) % m = 0 := by omega
      have hlt2 : (u.1 + m - v.1) % m < m := Nat.mod_lt _ (by omega)
      omega
    have hpos2 : 1 ≤ (u.1 + m - v.1) % m := by
      by_contra h0
      have hmod0 : (u.1 + m - v.1) % m = 0 := by omega
      have hlt1 : (v.1 + m - u.1) % m < m := Nat.mod_lt _ (by omega)
      omega
    omega

private lemma not_embeds_outStar_regTournament {n : ℕ} (hn : 2 ≤ n) :
    ¬ Embeds (outStar n) (regTournament n) := by
  rintro ⟨f, hfinj⟩
  set m := 2 * n - 3
  let c : Fin n := ⟨0, by omega⟩
  let u0 : Fin m := f c
  let leaves : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.1 ≠ 0)
  have hleaves_card : leaves.card = n - 1 := by
    have heq : leaves = Finset.univ.erase c := by
      ext i
      simp [leaves, c, Fin.ext_iff]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]
  let g : Fin n → ℕ := fun i => ((f i).1 + m - u0.1) % m
  have hg_maps : ∀ i ∈ leaves, g i ∈ Finset.Icc 1 (n - 2) := by
    intro i hi
    have hi0 : i.1 ≠ 0 := (Finset.mem_filter.mp hi).2
    have hadj : (regTournament n).Adj u0 (f i) := f.map_adj' ⟨rfl, hi0⟩
    rw [Finset.mem_Icc]
    exact hadj
  have hg_inj : Set.InjOn g leaves := by
    intro i₁ _ i₂ _ heq
    apply hfinj
    apply Fin.ext
    have h1 := (f i₁).2
    have h2 := (f i₂).2
    have hu0 := u0.2
    -- Since `(x + m - u0) % m = (y + m - u0) % m` for `x, y, u0 < m`, we have `x = y`.
    have hmod : ∀ x : ℕ, x < m →
        ((x + m - u0.1) % m = if u0.1 ≤ x then x - u0.1 else x + m - u0.1) := by
      intro x hx
      split_ifs with hle
      · have : x + m - u0.1 = (x - u0.1) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    dsimp [g] at heq
    rw [hmod (f i₁).1 h1, hmod (f i₂).1 h2] at heq
    split_ifs at heq <;> omega
  have hle : leaves.card ≤ (Finset.Icc 1 (n - 2)).card :=
    Finset.card_le_card_of_injOn g hg_maps hg_inj
  rw [hleaves_card, Nat.card_Icc] at hle
  omega

end Proof

/--
**The bound $2n - 2$ would be sharp.**

For every $n \ge 2$ there is an oriented tree on $n$ vertices — the out-star, with arcs from a
centre to the $n - 1$ other vertices — that embeds in no regular tournament on $2n - 3$ vertices:
every vertex of such a tournament has out-degree $n - 2 < n - 1$.
-/
theorem sumner_conjecture.variants.sharp (n : ℕ) (hn : 2 ≤ n) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (D : Digraph W) (_ : DecidableRel D.Adj),
      Fintype.card W = n ∧ IsOrientedTree D ∧
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : Digraph V) (_ : DecidableRel G.Adj),
        Fintype.card V = 2 * n - 3 ∧ G.IsTournament ∧ ¬ Embeds D G := by
  refine ⟨Fin n, inferInstance, inferInstance, outStar n,
    fun u v => by dsimp [outStar]; infer_instance,
    Fintype.card_fin n, outStar_isOrientedTree hn,
    Fin (2 * n - 3), inferInstance, inferInstance, regTournament n,
    fun u v => by dsimp [regTournament]; infer_instance,
    Fintype.card_fin (2 * n - 3), regTournament_isTournament hn,
    not_embeds_outStar_regTournament hn⟩

end SumnerUniversalTournamentConjecture
