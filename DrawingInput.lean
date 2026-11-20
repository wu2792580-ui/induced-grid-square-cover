import Certificate
namespace SquareCover
deriving instance DecidableEq for GridDirection

structure UnitTrace where
  first : GridDirection
  rest : List GridDirection

def UnitTrace.steps (t : UnitTrace) := t.first :: t.rest
def UnitTrace.lastPort (t : UnitTrace) := terminalPort (oppositePort t.first) t.rest

def incidentDirections {α : Type} (edges : List α) (pos : Nat → Point)
    (u v : α → Nat) (t : α → UnitTrace) (x : Point) : List GridDirection :=
  edges.flatMap fun i =>
    (if pos (u i) = x then [(t i).first] else []) ++
    (if pos (v i) = x then [(t i).lastPort] else [])

def usedPorts (dirs : List GridDirection) : Ports :=
  ⟨dirs.contains .west,dirs.contains .south,dirs.contains .east,dirs.contains .north⟩

private theorem used_spec (L : List GridDirection) (d : GridDirection) :
    portUsed (usedPorts L) d = true ↔ d∈L := by
  cases d <;> simp [portUsed,usedPorts,List.contains_iff_mem]

private theorem used_degree (L : List GridDirection) (h : L.length ≤ 3) :
    cntA (usedPorts L)+cntB (usedPorts L) ≤ 3 := by
  match L with
  | [] => decide
  | [a] => cases a <;> decide
  | [a,b] => cases a <;> cases b <;> decide
  | [a,b,c] => cases a <;> cases b <;> cases c <;> decide
  | _::_::_::_::_ => simp at h

structure TraceDrawing (α : Type) where
  edges : List α
  enum : ∀ i, i ∈ edges
  nodup : edges.Nodup
  n : Nat
  pos : Nat → Point
  inj : ∀ a b, a<n → b<n → pos a=pos b → a=b
  u : α → Nat
  v : α → Nat
  uBound : ∀ i, u i<n
  vBound : ∀ i, v i<n
  trace : α → UnitTrace
  finish : ∀ i, gridWalkEnd (pos (u i)) (trace i).steps = pos (v i)
  simple : ∀ i, (gridWalkVertices (pos (u i)) (trace i).steps).Nodup
  avoids : ∀ i a, a<n → pos a∈gridWalkVertices (pos (u i)) (trace i).steps →
    a=u i ∨ a=v i
  meetAtEnds : ∀ i j, i≠j → ∀ x, x∈gridWalkVertices (pos (u i)) (trace i).steps →
    x∈gridWalkVertices (pos (u j)) (trace j).steps →
    ∃ a, (a=u i ∨ a=v i) ∧ (a=u j ∨ a=v j) ∧ x=pos a
  simpleEdges : ∀ i j, i≠j → ∀ a b, (a=u i ∨ a=v i) → (a=u j ∨ a=v j) →
    (b=u i ∨ b=v i) → (b=u j ∨ b=v j) → a=b
  degree : ∀ x, (incidentDirections edges pos u v trace x).length ≤ 3

private theorem first_mem (p : Point) (s : List GridDirection) : p∈gridWalkVertices p s := by
  cases s <;> simp [gridWalkVertices]

private theorem last_neighbor (p : Point) (d : GridDirection) (s : List GridDirection) :
    gridNext (gridWalkEnd p (d::s)) (terminalPort (oppositePort d) s) ∈
      gridWalkVertices p (d::s) := by
  induction s generalizing p d with
  | nil => cases d <;> simp [gridWalkEnd,terminalPort,gridWalkVertices,gridNext,oppositePort]
  | cons e es ih => exact List.mem_cons_of_mem _ (ih (gridNext p d) e)

namespace TraceDrawing
variable {α : Type} (T : TraceDrawing α)
def portsAt (x : Point) := usedPorts (incidentDirections T.edges T.pos T.u T.v T.trace x)
def route (i : α) : GridEdgeInput :=
  ⟨T.pos (T.u i),(T.trace i).first,(T.trace i).rest,
    repSide (T.portsAt (T.pos (T.u i))),repSide (T.portsAt (T.pos (T.v i)))⟩

private theorem oneMeeting (i j : α) (ne : i≠j) (x y : Point)
    (xi : x∈gridWalkVertices (T.pos (T.u i)) (T.trace i).steps)
    (xj : x∈gridWalkVertices (T.pos (T.u j)) (T.trace j).steps)
    (yi : y∈gridWalkVertices (T.pos (T.u i)) (T.trace i).steps)
    (yj : y∈gridWalkVertices (T.pos (T.u j)) (T.trace j).steps) : x=y := by
  obtain ⟨a,ai,aj,rfl⟩ := T.meetAtEnds i j ne x xi xj
  obtain ⟨b,bi,bj,rfl⟩ := T.meetAtEnds i j ne y yi yj
  exact congrArg T.pos (T.simpleEdges i j ne a b ai aj bi bj)

private theorem portAtEnd (i : α) (a : Nat) (ha : a=T.u i ∨ a=T.v i) :
    ∃ d, EndpointAt (T.route i) (T.portsAt (T.pos a)) (T.pos a) d ∧
      portUsed (T.portsAt (T.pos a)) d=true ∧
      gridNext (T.pos a) d∈gridWalkVertices (T.pos (T.u i)) (T.trace i).steps := by
  rcases ha with rfl | rfl
  · refine ⟨(T.trace i).first,EndpointAt.start rfl,(used_spec ..).2 ?_,
      List.mem_cons_of_mem _ (first_mem _ _)⟩
    exact List.mem_flatMap.mpr ⟨i,T.enum i,by simp⟩
  · have he : gridWalkEnd (T.route i).start (T.route i).dirs=T.pos (T.v i) := T.finish i
    refine ⟨(T.trace i).lastPort,?_,(used_spec ..).2 ?_,?_⟩
    · rw [← he]
      exact EndpointAt.finish (by rw [he]; rfl)
    · exact List.mem_flatMap.mpr ⟨i,T.enum i,by simp⟩
    · rw [← T.finish i]
      exact last_neighbor .. 

def toGridDrawing : GridDrawing α where
  edges := T.edges
  allEdges := T.enum
  noRepeats := T.nodup
  n := T.n
  pos := T.pos
  injOn := T.inj
  ports := T.portsAt
  degree := fun x => used_degree _ (T.degree x)
  g := T.route
  u := T.u
  v := T.v
  ub := T.uBound
  vb := T.vBound
  startAt := fun _ => rfl
  endAt := T.finish
  startSide := fun _ => rfl
  endSide := fun _ => rfl
  simple := T.simple
  labels := T.avoids
  once := fun i j ne x xi xj y yi yj => T.oneMeeting i j ne x y xi xj yi yj
  meeting := by
    intro i j ne x xi xj
    obtain ⟨a,ai,aj,rfl⟩ := T.meetAtEnds i j ne x xi xj
    obtain ⟨s,si,su,sm⟩ := T.portAtEnd i a ai
    obtain ⟨t,tj,tu,tm⟩ := T.portAtEnd j a aj
    refine ⟨s,t,si,tj,su,tu,?_⟩
    rintro rfl
    have eqn := T.oneMeeting i j ne _ _ xi xj sm tm
    cases s <;> simp [gridNext,Prod.ext_iff] at eqn <;> omega

theorem certificate_reduction (k : Nat) :
    let D := T.toGridDrawing
    (∃ I : List (Fin D.outputEdges.length), I.length ≤ D.outputEdges.length ∧
       checkCertificate D.outputEdges (D.forced.length+((D.edges.map D.offset).sum+min k D.n)) I = true)
    ↔ HasOriginalVC (T.edges.map (fun i => (T.u i,T.v i))) k :=
  T.toGridDrawing.drawn_certificate_reduction k
end TraceDrawing
#print axioms TraceDrawing.certificate_reduction
end SquareCover
