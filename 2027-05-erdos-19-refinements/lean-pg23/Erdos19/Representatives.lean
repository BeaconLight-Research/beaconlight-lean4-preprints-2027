import Erdos19.Index

/-! The thirty rows of plane_split_indices.txt, regrouped by color. Each
partition, matching condition and lower-bound witness is checked in Lean. -/
namespace Erdos19
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def roots : List Mask := [0,1,3,7,13,15,23,31,63,87,95,127,141,143,159,191,243,247,255,415,447,503,511,895,1023,1527,1535,2047,4095,8191]
private theorem root0 : ExactIndex 0 (indexFormula 0) := by
  have value : indexFormula 0 = 13 := by decide
  rw [value]
  constructor
  · refine ⟨[[28],[35],[0],[42],[7],[49],[14],[56],[70],[21],[84],[63],[77]], ?_, ?_, ?_⟩ <;> decide
  · intro j hj
    have bound := intact_bound hj
    have total : weight (indicator intact) (edges 0) = 13 := by decide
    rw [total] at bound
    omega

private theorem root1 : ExactIndex 1 (indexFormula 1) := by
  have value : indexFormula 1 = 12 := by decide
  rw [value]
  constructor
  · refine ⟨[[4,28],[2,35],[1,42],[6,7],[3,49],[5,14],[56],[70],[21],[84],[63],[77]], ?_, ?_, ?_⟩ <;> decide
  · intro j hj
    have bound := intact_bound hj
    have total : weight (indicator intact) (edges 1) = 12 := by decide
    rw [total] at bound
    omega

private theorem root3 : ExactIndex 3 (indexFormula 3) := by
  have value : indexFormula 3 = 11 := by decide
  rw [value]
  constructor
  · refine ⟨[[28,6,10],[2,11,35],[1,42,13],[8,3,49],[5,14],[4,12,56],[9,70],[21],[84],[63],[77]], ?_, ?_, ?_⟩ <;> decide
  · intro j hj
    have bound := intact_bound hj
    have total : weight (indicator intact) (edges 3) = 11 := by decide
    rw [total] at bound
    omega

private theorem root7 : ExactIndex 7 (indexFormula 7) := by
  have value : indexFormula 7 = 10 := by decide
  rw [value]
  constructor
  · refine ⟨[[8,28,6],[15,35,3,13],[2,9,42,20],[1,11,49],[4,16,56],[18,5,70],[10,17,21],[19,84],[63],[12,77]], ?_, ?_, ?_⟩ <;> decide
  · intro j hj
    have bound := intact_bound hj
    have total : weight (indicator intact) (edges 7) = 10 := by decide
    rw [total] at bound
    omega

private theorem root13 : ExactIndex 13 (indexFormula 13) := by
  have value : indexFormula 13 = 10 := by decide
  rw [value]
  constructor
  · refine ⟨[[2,42,20,26],[4,28,17,27],[1,15,56],[22,63],[18,5,70],[16,23,3,77],[35,6],[25,49],[19,84],[7,24]], ?_, ?_, ?_⟩ <;> decide
  · intro j hj
    have bound := intact_bound hj
    have total : weight (indicator intact) (edges 13) = 10 := by decide
    rw [total] at bound
    omega

private theorem root15 : ExactIndex 15 (indexFormula 15) := by
  have value : indexFormula 15 = 10 := by decide
  rw [value]
  constructor
  · refine ⟨[[2,42,10,20,26],[4,28,12,27],[1,15,56],[8,22,63],[11,18,5,70],[16,23,3,13,77],[35,6,17],[25,49],[9,19,84],[24]], ?_, ?_, ?_⟩ <;> decide
  · intro j hj
    have bound := degree_bound 3 hj
    have total : weight (indicator (fun e => (vertices e).contains 3)) (edges 15) = 10 := by decide
    rw [total] at bound
    omega

private theorem root23 : ExactIndex 23 (indexFormula 23) := by
  have value : indexFormula 23 = 9 := by decide
  rw [value]
  constructor
  · refine ⟨[[34,35,12,19],[4,31,42,20],[8,29,3,49],[1,15,32,56],[16,30,5,70],[33,10,17,21],[9,18,84],[2,11,63],[6,13,77]], ?_, ?_, ?_⟩ <;> decide
  · intro j hj
    have bound := intact_bound hj
    have total : weight (indicator intact) (edges 23) = 9 := by decide
    rw [total] at bound
    omega

private theorem root31 : ExactIndex 31 (indexFormula 31) := by
  have value : indexFormula 31 = 10 := by decide
  rw [value]
  constructor
  · refine ⟨[[2,35,12,26],[4,29,42],[15,34,10,56,27],[1,22,17,63],[11,18,5,70],[31,16,23,77],[9,32,6,84],[8,25,3,49,20],[33,30,19],[13,24]], ?_, ?_, ?_⟩ <;> decide
  · intro j hj
    have bound := degree_bound 3 hj
    have total : weight (indicator (fun e => (vertices e).contains 3)) (edges 31) = 10 := by decide
    rw [total] at bound
    omega

private theorem root63 : ExactIndex 63 (indexFormula 63) := by
  have value : indexFormula 63 = 10 := by decide
  rw [value]
  constructor
  · refine ⟨[[1,37,42,13,24],[8,31,36,49],[4,33,12,56,27],[9,34,39,19,63],[11,38,6,70],[18,40,30,84],[16,23,41,3,26],[22,32,5,17],[2,25,10,20],[15,29,77]], ?_, ?_, ?_⟩ <;> decide
  · intro j hj
    have bound := degree_bound 1 hj
    have total : weight (indicator (fun e => (vertices e).contains 1)) (edges 63) = 10 := by decide
    rw [total] at bound
    omega

private theorem root87 : ExactIndex 87 (indexFormula 87) := by
  have value : indexFormula 87 = 10 := by decide
  rw [value]
  constructor
  · refine ⟨[[8,2,32,56],[15,31,35,46],[11,18,5,70],[1,16,44,49],[9,45,34,19,63],[47,3,10,20,21],[33,48,13,77],[4,29,43,12],[30,6,17],[84]], ?_, ?_, ?_⟩ <;> decide
  · intro j hj
    have bound := degree_bound 2 hj
    have total : weight (indicator (fun e => (vertices e).contains 2)) (edges 87) = 10 := by decide
    rw [total] at bound
    omega

private theorem root95 : ExactIndex 95 (indexFormula 95) := by
  have value : indexFormula 95 = 10 := by decide
  rw [value]
  constructor
  · refine ⟨[[8,33,43,56,24],[15,35,3,26],[4,11,32,70],[1,16,25,49],[31,45,19,63],[22,47,44,10,20],[2,29,48,77],[9,18,46,12,27],[34,6,13,17],[23,30,5,84]], ?_, ?_, ?_⟩ <;> decide
  · intro j hj
    have bound := degree_bound 2 hj
    have total : weight (indicator (fun e => (vertices e).contains 2)) (edges 95) = 10 := by decide
    rw [total] at bound
    omega

private theorem root127 : ExactIndex 127 (indexFormula 127) := by
  have value : indexFormula 127 = 10 := by decide
  rw [value]
  constructor
  · refine ⟨[[1,29,48,49,27],[8,18,43,56],[4,31,47,39,63],[15,9,37,46,70],[22,38,44,84],[16,40,3,13,19],[33,45,30,41,6],[23,34,5,12,20,26],[25,32,10,17,24],[2,11,36,77]], ?_, ?_, ?_⟩ <;> decide
  · intro j hj
    have bound := degree_bound 1 hj
    have total : weight (indicator (fun e => (vertices e).contains 1)) (edges 127) = 10 := by decide
    rw [total] at bound
    omega

private theorem root141 : ExactIndex 141 (indexFormula 141) := by
  have value : indexFormula 141 = 12 := by decide
  rw [value]
  constructor
  · refine ⟨[[2,42,53,20,26],[4,28,17,27],[1,15,51,56],[22,50,63],[18,5,70],[23,84],[52,35,3],[16,25,54,77],[6,7],[55],[19],[24]], ?_, ?_, ?_⟩ <;> decide
  · intro j hj
    have bound := degree_bound 3 hj
    have total : weight (indicator (fun e => (vertices e).contains 3)) (edges 141) = 12 := by decide
    rw [total] at bound
    omega

private theorem root143 : ExactIndex 143 (indexFormula 143) := by
  have value : indexFormula 143 = 12 := by decide
  rw [value]
  constructor
  · refine ⟨[[2,42,53,20,26],[4,28,12,27],[15,10,56],[8,22,50,63],[11,18,5,70],[9,23,51,84],[52,35,3,13,17],[16,25,54,77],[1,6],[55],[19],[24]], ?_, ?_, ?_⟩ <;> decide
  · intro j hj
    have bound := degree_bound 3 hj
    have total : weight (indicator (fun e => (vertices e).contains 3)) (edges 143) = 12 := by decide
    rw [total] at bound
    omega

private theorem root159 : ExactIndex 159 (indexFormula 159) := by
  have value : indexFormula 159 = 12 := by decide
  rw [value]
  constructor
  · refine ⟨[[2,35,12,26],[4,31,42,53,20],[15,33,51,56,27],[22,34,17,63],[9,18,50,70],[16,23,3,13,77],[29,52,10,84],[8,25,32,54],[1,11,6],[30,5,55],[19],[24]], ?_, ?_, ?_⟩ <;> decide
  · intro j hj
    have bound := degree_bound 3 hj
    have total : weight (indicator (fun e => (vertices e).contains 3)) (edges 159) = 12 := by decide
    rw [total] at bound
    omega

private theorem root191 : ExactIndex 191 (indexFormula 191) := by
  have value : indexFormula 191 = 12 := by decide
  rw [value]
  constructor
  · refine ⟨[[2,41,42,13,20],[4,33,12,56,27],[1,15,25,50,63],[8,22,32,70],[11,18,39,3,77],[38,23,51,84],[29,40,52,53,17],[31,16,54,10],[36,30,6],[34,37,5,55,26],[9,19],[24]], ?_, ?_, ?_⟩ <;> decide
  · intro j hj
    have bound := degree_bound 3 hj
    have total : weight (indicator (fun e => (vertices e).contains 3)) (edges 191) = 12 := by decide
    rw [total] at bound
    omega

private theorem root243 : ExactIndex 243 (indexFormula 243) := by
  have value : indexFormula 243 = 10 := by decide
  rw [value]
  constructor
  · refine ⟨[[1,30,39,14],[8,36,34,55,56],[4,32,48,70],[2,9,45,50,63],[38,3,51,21],[29,40,52,84],[31,41,46,12],[33,43,54,5,13],[47,37,6,10],[11,44,53,77]], ?_, ?_, ?_⟩ <;> decide
  · intro j hj
    have bound := degree_bound 1 hj
    have total : weight (indicator (fun e => (vertices e).contains 1)) (edges 243) = 10 := by decide
    rw [total] at bound
    omega

private theorem root247 : ExactIndex 247 (indexFormula 247) := by
  have value : indexFormula 247 = 10 := by decide
  rw [value]
  constructor
  · refine ⟨[[1,16,43,55,56],[8,50,3,20,21],[4,34,39,17,63],[9,32,54,48,70],[38,52,44,13,84],[2,29,40,47,53],[31,18,45,41,46],[11,36,5,51,19],[15,30,37,10],[33,6,12,77]], ?_, ?_, ?_⟩ <;> decide
  · intro j hj
    have bound := degree_bound 1 hj
    have total : weight (indicator (fun e => (vertices e).contains 1)) (edges 247) = 10 := by decide
    rw [total] at bound
    omega

private theorem root255 : ExactIndex 255 (indexFormula 255) := by
  have value : indexFormula 255 = 12 := by decide
  rw [value]
  constructor
  · refine ⟨[[2,38,43,12,56],[4,11,34,39,63],[15,29,50,5,70],[22,16,44,53,77],[18,40,46,13,84],[23,41,48,51,20,26],[8,31,52,37,27],[9,45,32,54,3],[1,36,30,6,17],[33,25,47,55],[10,19],[24]], ?_, ?_, ?_⟩ <;> decide
  · intro j hj
    have bound := degree_bound 3 hj
    have total : weight (indicator (fun e => (vertices e).contains 3)) (edges 255) = 12 := by decide
    rw [total] at bound
    omega

private theorem root415 : ExactIndex 415 (indexFormula 415) := by
  have value : indexFormula 415 = 12 := by decide
  rw [value]
  constructor
  · refine ⟨[[2,35,51,60,26],[4,33,42,13,58],[15,9,34,63],[22,16,50,5,70],[31,18,57,12,77],[23,61,10,20,84],[8,52,3,53,62,27],[1,30,54,17],[11,32,6],[29,55],[59,19],[25,24]], ?_, ?_, ?_⟩ <;> decide
  · intro j hj
    have bound := degree_bound 3 hj
    have total : weight (indicator (fun e => (vertices e).contains 3)) (edges 415) = 12 := by decide
    rw [total] at bound
    omega

private theorem root447 : ExactIndex 447 (indexFormula 447) := by
  have value : indexFormula 447 = 12 := by decide
  rw [value]
  constructor
  · refine ⟨[[2,29,42,10,58],[4,25,50,17,63],[15,32,57,70,26],[22,16,39,3,77],[18,40,30,60,84],[23,34,59,5,12,20],[38,52,61,53,27],[1,36,54,51,62],[8,31,37,6],[11,33,41,55],[9,19],[13,24]], ?_, ?_, ?_⟩ <;> decide
  · intro j hj
    have bound := degree_bound 3 hj
    have total : weight (indicator (fun e => (vertices e).contains 3)) (edges 447) = 12 := by decide
    rw [total] at bound
    omega

private theorem root503 : ExactIndex 503 (indexFormula 503) := by
  have value : indexFormula 503 = 10 := by decide
  rw [value]
  constructor
  · refine ⟨[[1,32,48,53,21],[8,29,54,46,70],[4,34,59,17,63],[9,18,43,60,84],[15,38,30,39,3],[33,40,47,57,13,19],[2,16,41,44,51,62],[31,36,52,5,12,58],[11,50,6,10,20],[45,37,61,55,77]], ?_, ?_, ?_⟩ <;> decide
  · intro j hj
    have bound := degree_bound 1 hj
    have total : weight (indicator (fun e => (vertices e).contains 1)) (edges 503) = 10 := by decide
    rw [total] at bound
    omega

private theorem root511 : ExactIndex 511 (indexFormula 511) := by
  have value : indexFormula 511 = 12 := by decide
  rw [value]
  constructor
  · refine ⟨[[2,9,45,50,63],[4,11,37,46,70],[15,29,39,3,77],[22,38,43,60,84],[18,34,59,5,12,27],[23,32,61,10,17],[40,52,48,53,20,26],[1,16,54,44,51,62],[33,25,47,6,58],[8,36,30,57,55],[31,41,19],[13,24]], ?_, ?_, ?_⟩ <;> decide
  · intro j hj
    have bound := degree_bound 3 hj
    have total : weight (indicator (fun e => (vertices e).contains 3)) (edges 511) = 12 := by decide
    rw [total] at bound
    omega

private theorem root895 : ExactIndex 895 (indexFormula 895) := by
  have value : indexFormula 895 = 12 := by decide
  rw [value]
  constructor
  · refine ⟨[[8,31,36,49,60],[15,9,57,70,69],[11,23,37,64,77],[22,43,5,20,84],[4,29,34,48,58,27],[25,47,41,66,19,67],[1,18,30,39,17,65],[33,45,59,46,10,24],[2,40,32,61,12],[16,6,13],[38,44,62],[3,68,26]], ?_, ?_, ?_⟩ <;> decide
  · intro j hj
    have bound := degree_bound 4 hj
    have total : weight (indicator (fun e => (vertices e).contains 4)) (edges 895) = 12 := by decide
    rw [total] at bound
    omega

private theorem root1023 : ExactIndex 1023 (indexFormula 1023) := by
  have value : indexFormula 1023 = 12 := by decide
  rw [value]
  constructor
  · refine ⟨[[2,37,61,12,77],[4,11,32,57,70],[1,15,25,66,58,67],[22,40,68,60,84],[18,39,5,51,17,26],[38,23,34,48,53,62],[8,52,59,64,20,27],[36,30,54,3,10],[31,45,50,6,69],[29,47,41,44,55],[9,16,43,19,65],[33,46,13,24]], ?_, ?_, ?_⟩ <;> decide
  · intro j hj
    have bound := degree_bound 3 hj
    have total : weight (indicator (fun e => (vertices e).contains 3)) (edges 1023) = 12 := by decide
    rw [total] at bound
    omega

private theorem root1527 : ExactIndex 1527 (indexFormula 1527) := by
  have value : indexFormula 1527 = 11 := by decide
  rw [value]
  constructor
  · refine ⟨[[1,48,51,20,21],[8,2,43,59,63],[31,16,54,44,77],[33,52,39,61,10,17],[15,38,76,46,13,58],[4,29,45,34,57,71],[40,47,37,3,55,62],[11,18,50,5,72,75],[36,30,41,6,12,74],[9,32,73,19,84],[53,60]], ?_, ?_, ?_⟩ <;> decide
  · intro j hj
    have bound := packing_bound hj
    have total : weight (halfSize) (edges 1527) = 62 := by decide
    rw [total] at bound
    omega

private theorem root1535 : ExactIndex 1535 (indexFormula 1535) := by
  have value : indexFormula 1535 = 12 := by decide
  rw [value]
  constructor
  · refine ⟨[[2,40,30,58,63],[4,29,44,51,84],[15,31,39,77],[22,16,50,10,60,27],[18,76,47,41,71,26],[1,23,32,61,53,17],[9,45,52,57,72,20],[11,33,54,46,73],[8,34,37,6,13,75],[38,25,48,55,74],[36,59,3,12,19],[43,5,62,24]], ?_, ?_, ?_⟩ <;> decide
  · intro j hj
    have bound := degree_bound 3 hj
    have total : weight (indicator (fun e => (vertices e).contains 3)) (edges 1535) = 12 := by decide
    rw [total] at bound
    omega

private theorem root2047 : ExactIndex 2047 (indexFormula 2047) := by
  have value : indexFormula 2047 = 12 := by decide
  rw [value]
  constructor
  · refine ⟨[[11,23,57,68,77],[16,76,61,10,58,24],[2,43,59,66,17,67],[30,44,55,20,84],[4,25,50,3,71,69],[1,18,47,39,64,62],[8,31,36,46,53,19],[15,9,33,73,60],[29,34,54,5,12,75],[38,52,48,13,74,27],[22,40,37,51,65],[45,32,41,6,72,26]], ?_, ?_, ?_⟩ <;> decide
  · intro j hj
    have bound := degree_bound 3 hj
    have total : weight (indicator (fun e => (vertices e).contains 3)) (edges 2047) = 12 := by decide
    rw [total] at bound
    omega

private theorem root4095 : ExactIndex 4095 (indexFormula 4095) := by
  have value : indexFormula 4095 = 13 := by decide
  rw [value]
  constructor
  · refine ⟨[[1,22,57,68,80,27],[8,31,18,51,75,65],[4,30,66,73,84],[9,33,23,50,12,60],[38,76,52,61,71],[40,34,6,13,17,69],[11,83,37,3,19,67],[36,47,41,72,62,24],[16,43,59,5,55,74],[2,32,44,10,58,26],[29,45,54,64,79,82],[15,25,46,53,20,81],[39,48,78]], ?_, ?_, ?_⟩ <;> decide
  · intro j hj
    have bound := packing_bound hj
    have total : weight (halfSize) (edges 4095) = 74 := by decide
    rw [total] at bound
    omega

private theorem root8191 : ExactIndex 8191 (indexFormula 8191) := by
  have value : indexFormula 8191 = 13 := by decide
  rw [value]
  constructor
  · refine ⟨[[43,37,61,55,17,81],[1,39,66,13,19,86],[88,50,44,68,62,24],[8,2,46,73,20,26],[4,31,57,51,75,69],[15,9,33,53,80,27],[11,38,76,64,58,82],[22,16,40,34,60,87],[18,45,83,89,71,65],[29,23,47,41,3,67],[25,52,90,5,72,78],[36,30,54,48,10,74],[32,59,6,12,79,85]], ?_, ?_, ?_⟩ <;> decide
  · intro j hj
    have bound := packing_bound hj
    have total : weight (halfSize) (edges 8191) = 78 := by decide
    rw [total] at bound
    omega

theorem roots_exact (m : Mask) (h : m ∈ roots) : ExactIndex m (indexFormula m) := by
  simp only [roots, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact root0
  · exact root1
  · exact root3
  · exact root7
  · exact root13
  · exact root15
  · exact root23
  · exact root31
  · exact root63
  · exact root87
  · exact root95
  · exact root127
  · exact root141
  · exact root143
  · exact root159
  · exact root191
  · exact root243
  · exact root247
  · exact root255
  · exact root415
  · exact root447
  · exact root503
  · exact root511
  · exact root895
  · exact root1023
  · exact root1527
  · exact root1535
  · exact root2047
  · exact root4095
  · exact root8191
end Erdos19
