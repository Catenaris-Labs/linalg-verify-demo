module {
  func.func @add_func_kernel_rank_1(%arg0: memref<?xi8>, %arg1: memref<?xi8>, %arg2: memref<?xf32> {tt.divisibility = 16 : i32, tt.tensor_kind = 0 : i32}, %arg3: memref<?xf32> {tt.divisibility = 16 : i32, tt.tensor_kind = 0 : i32}, %arg4: i32, %arg5: memref<?xf32> {tt.divisibility = 16 : i32, tt.tensor_kind = 1 : i32}, %arg6: i32, %arg7: i32, %arg8: i32, %arg9: i32, %arg10: i32, %arg11: i32, %arg12: i32, %arg13: i32) attributes {SyncBlockLockArgIdx = 0 : i64, WorkspaceArgIdx = 1 : i64, global_kernel = "local", mix_mode = "aiv", parallel_mode = "simd"} {
    %c0 = arith.constant 0 : index
    %c4 = arith.constant 4 : index
    %c4_i64 = arith.constant 4 : i64
    %0 = arith.extsi %arg11 : i32 to i64
    %1 = arith.muli %0, %c4_i64 : i64
    %2 = arith.trunci %1 : i64 to i32
    %3 = arith.index_cast %2 : i32 to index
    %reinterpret_cast = memref.reinterpret_cast %arg2 to offset: [%3], sizes: [4], strides: [1] : memref<?xf32> to memref<4xf32, strided<[1], offset: ?>>
    %alloc = memref.alloc() : memref<4xf32>
    %4 = arith.addi %3, %c4 : index
    %5 = arith.maxsi %3, %c0 : index
    %6 = arith.minsi %4, %5 : index
    %7 = arith.subi %6, %3 : index
    %8 = arith.subi %4, %6 : index
    %9 = arith.index_cast %arg6 : i32 to index
    %10 = arith.maxsi %3, %9 : index
    %11 = arith.minsi %4, %10 : index
    %12 = arith.subi %11, %3 : index
    %13 = arith.maxsi %7, %c0 : index
    %14 = arith.addi %7, %8 : index
    %15 = arith.minsi %14, %12 : index
    %16 = arith.subi %15, %13 : index
    %subview = memref.subview %reinterpret_cast[%13] [%16] [1] : memref<4xf32, strided<[1], offset: ?>> to memref<?xf32, strided<[1], offset: ?>>
    %subview_0 = memref.subview %alloc[%13] [%16] [1] : memref<4xf32> to memref<?xf32, strided<[1], offset: ?>>
    memref.copy %subview, %subview_0 : memref<?xf32, strided<[1], offset: ?>> to memref<?xf32, strided<[1], offset: ?>>
    %17 = bufferization.to_tensor %alloc restrict writable : memref<4xf32> to tensor<4xf32>
    %reinterpret_cast_1 = memref.reinterpret_cast %arg3 to offset: [%3], sizes: [4], strides: [1] : memref<?xf32> to memref<4xf32, strided<[1], offset: ?>>
    %alloc_2 = memref.alloc() : memref<4xf32>
    %subview_3 = memref.subview %reinterpret_cast_1[%13] [%16] [1] : memref<4xf32, strided<[1], offset: ?>> to memref<?xf32, strided<[1], offset: ?>>
    %subview_4 = memref.subview %alloc_2[%13] [%16] [1] : memref<4xf32> to memref<?xf32, strided<[1], offset: ?>>
    memref.copy %subview_3, %subview_4 : memref<?xf32, strided<[1], offset: ?>> to memref<?xf32, strided<[1], offset: ?>>
    %18 = bufferization.to_tensor %alloc_2 restrict writable : memref<4xf32> to tensor<4xf32>
    %19 = arith.sitofp %arg4 : i32 to f32
    %20 = tensor.empty() : tensor<4xf32>
    %21 = linalg.fill ins(%19 : f32) outs(%20 : tensor<4xf32>) -> tensor<4xf32>
    %22 = arith.mulf %18, %21 : tensor<4xf32>
    %23 = arith.addf %17, %22 : tensor<4xf32>
    %reinterpret_cast_5 = memref.reinterpret_cast %arg5 to offset: [%3], sizes: [4], strides: [1] : memref<?xf32> to memref<4xf32, strided<[1], offset: ?>>
    %extracted_slice = tensor.extract_slice %23[%13] [%16] [1] : tensor<4xf32> to tensor<?xf32>
    %subview_6 = memref.subview %reinterpret_cast_5[%13] [%16] [1] : memref<4xf32, strided<[1], offset: ?>> to memref<?xf32, strided<[1], offset: ?>>
    bufferization.materialize_in_destination %extracted_slice in writable %subview_6 : (tensor<?xf32>, memref<?xf32, strided<[1], offset: ?>>) -> ()
    return
  }
}

