module {
  func.func @triton_poi_fused_clamp_0(%arg0: memref<?xi8>, %arg1: memref<?xi8>, %arg2: memref<?xf32> {tt.divisibility = 16 : i32, tt.tensor_kind = 0 : i32}, %arg3: memref<?xf32> {tt.divisibility = 16 : i32, tt.tensor_kind = 1 : i32}, %arg4: i32, %arg5: i32, %arg6: i32, %arg7: i32, %arg8: i32, %arg9: i32, %arg10: i32) attributes {SyncBlockLockArgIdx = 0 : i64, WorkspaceArgIdx = 1 : i64, global_kernel = "local", mix_mode = "aiv", parallel_mode = "simd"} {
    %c3 = arith.constant 3 : index
    %c4 = arith.constant 4 : index
    %cst = arith.constant 5.000000e-01 : f32
    %c4_i32 = arith.constant 4 : i32
    %cst_0 = arith.constant -5.000000e-01 : f32
    %0 = tensor.empty() : tensor<4xf32>
    %1 = linalg.fill ins(%cst_0 : f32) outs(%0 : tensor<4xf32>) -> tensor<4xf32>
    %2 = linalg.fill ins(%cst : f32) outs(%0 : tensor<4xf32>) -> tensor<4xf32>
    %3 = arith.muli %arg8, %c4_i32 : i32
    %4 = arith.index_cast %3 : i32 to index
    %reinterpret_cast = memref.reinterpret_cast %arg2 to offset: [%4], sizes: [4], strides: [1] : memref<?xf32> to memref<4xf32, strided<[1], offset: ?>>
    %alloc = memref.alloc() : memref<4xf32>
    %5 = arith.addi %4, %c4 : index
    %6 = arith.maxsi %4, %c3 : index
    %7 = arith.minsi %5, %6 : index
    %8 = arith.subi %7, %4 : index
    %subview = memref.subview %reinterpret_cast[0] [%8] [1] : memref<4xf32, strided<[1], offset: ?>> to memref<?xf32, strided<[1], offset: ?>>
    %subview_1 = memref.subview %alloc[0] [%8] [1] : memref<4xf32> to memref<?xf32, strided<[1]>>
    memref.copy %subview, %subview_1 : memref<?xf32, strided<[1], offset: ?>> to memref<?xf32, strided<[1]>>
    %9 = bufferization.to_tensor %alloc restrict writable : memref<4xf32> to tensor<4xf32>
    %10 = arith.cmpf ogt, %9, %1 : tensor<4xf32>
    %11 = arith.cmpf une, %9, %9 : tensor<4xf32>
    %12 = arith.ori %10, %11 : tensor<4xi1>
    %13 = arith.select %12, %9, %1 : tensor<4xi1>, tensor<4xf32>
    %14 = arith.cmpf olt, %13, %2 : tensor<4xf32>
    %15 = arith.cmpf une, %13, %13 : tensor<4xf32>
    %16 = arith.ori %14, %15 : tensor<4xi1>
    %17 = arith.select %16, %13, %2 : tensor<4xi1>, tensor<4xf32>
    %reinterpret_cast_2 = memref.reinterpret_cast %arg3 to offset: [%4], sizes: [4], strides: [1] : memref<?xf32> to memref<4xf32, strided<[1], offset: ?>>
    %extracted_slice = tensor.extract_slice %17[0] [%8] [1] : tensor<4xf32> to tensor<?xf32>
    %subview_3 = memref.subview %reinterpret_cast_2[0] [%8] [1] : memref<4xf32, strided<[1], offset: ?>> to memref<?xf32, strided<[1], offset: ?>>
    bufferization.materialize_in_destination %extracted_slice in writable %subview_3 : (tensor<?xf32>, memref<?xf32, strided<[1], offset: ?>>) -> ()
    return
  }
}

