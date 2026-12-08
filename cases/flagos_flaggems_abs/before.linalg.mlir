module {
  func.func @triton_poi_fused_abs_0(%arg0: memref<?xi8>, %arg1: memref<?xi8>, %arg2: memref<?xf32> {tt.divisibility = 16 : i32, tt.tensor_kind = 0 : i32}, %arg3: memref<?xf32> {tt.divisibility = 16 : i32, tt.tensor_kind = 1 : i32}, %arg4: i32, %arg5: i32, %arg6: i32, %arg7: i32, %arg8: i32, %arg9: i32, %arg10: i32) attributes {SyncBlockLockArgIdx = 0 : i64, WorkspaceArgIdx = 1 : i64, global_kernel = "local", mix_mode = "aiv", parallel_mode = "simd"} {
    %c3 = arith.constant 3 : index
    %c4 = arith.constant 4 : index
    %c4_i32 = arith.constant 4 : i32
    %0 = arith.muli %arg8, %c4_i32 : i32
    %1 = arith.index_cast %0 : i32 to index
    %reinterpret_cast = memref.reinterpret_cast %arg2 to offset: [%1], sizes: [4], strides: [1] : memref<?xf32> to memref<4xf32, strided<[1], offset: ?>>
    %alloc = memref.alloc() : memref<4xf32>
    %2 = arith.addi %1, %c4 : index
    %3 = arith.maxsi %1, %c3 : index
    %4 = arith.minsi %2, %3 : index
    %5 = arith.subi %4, %1 : index
    %subview = memref.subview %reinterpret_cast[0] [%5] [1] : memref<4xf32, strided<[1], offset: ?>> to memref<?xf32, strided<[1], offset: ?>>
    %subview_0 = memref.subview %alloc[0] [%5] [1] : memref<4xf32> to memref<?xf32, strided<[1]>>
    memref.copy %subview, %subview_0 : memref<?xf32, strided<[1], offset: ?>> to memref<?xf32, strided<[1]>>
    %6 = bufferization.to_tensor %alloc restrict writable : memref<4xf32> to tensor<4xf32>
    %7 = math.absf %6 : tensor<4xf32>
    %reinterpret_cast_1 = memref.reinterpret_cast %arg3 to offset: [%1], sizes: [4], strides: [1] : memref<?xf32> to memref<4xf32, strided<[1], offset: ?>>
    %extracted_slice = tensor.extract_slice %7[0] [%5] [1] : tensor<4xf32> to tensor<?xf32>
    %subview_2 = memref.subview %reinterpret_cast_1[0] [%5] [1] : memref<4xf32, strided<[1], offset: ?>> to memref<?xf32, strided<[1], offset: ?>>
    bufferization.materialize_in_destination %extracted_slice in writable %subview_2 : (tensor<?xf32>, memref<?xf32, strided<[1], offset: ?>>) -> ()
    return
  }
}

